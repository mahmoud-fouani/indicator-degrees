"""Proved minimal linear recurrences for column k of Hardin's array A227442:
T(n,k) = number of n X k 0,1 arrays indicating the 2 X 2 subblocks of some (n+1) X (k+1)
binary array that have two adjacent 1's and two adjacent 0's.

Method (a proof, not a fit):
 1. Reading the big array row by row, the n X k indicator array is the output word of a
    nondeterministic automaton whose states are the k+1 bit rows.  T(n,k) is the number of
    distinct output words of length n, i.e. the number of length-n words accepted by its
    determinization D (subset construction, all nonempty subsets accepting).
 2. D is minimized (partition refinement).  If D has m states, then T(n,k) = u^T A^n v for an
    m X m matrix A, so T(.,k) satisfies a linear recurrence of order <= m.
 3. Berlekamp-Massey on exact terms gives the minimal recurrence (order L <= m).  The residual
    b(n) = T(n,k) - sum c_i T(n-i,k), n > L, also has linear complexity <= m, so b vanishes
    identically once it vanishes on m consecutive values.  We check exactly up to n = L + m + 2.
"""
import sys, itertools
from fractions import Fraction as Fr

def pred(a, b, c, d):          # two adjacent 1's and two adjacent 0's in the 2 X 2 block [[a,b],[c,d]]
    return a + b + c + d == 2 and not (a == d and b == c and a != b)

def build(k):
    W = k + 1
    rows = list(itertools.product((0, 1), repeat=W))
    R = len(rows)
    # succ[r][lab] = bitmask of next rows s producing output row lab from (r, s)
    succ = [dict() for _ in range(R)]
    for i, r in enumerate(rows):
        for j, s in enumerate(rows):
            lab = 0
            for t in range(k):
                if pred(r[t], r[t + 1], s[t], s[t + 1]): lab |= 1 << t
            succ[i][lab] = succ[i].get(lab, 0) | (1 << j)
    full = (1 << R) - 1
    index = {full: 0}; states = [full]; trans = []
    q = 0
    while q < len(states):
        S = states[q]; q += 1
        d = {}
        x = S
        while x:
            low = x & -x; i = low.bit_length() - 1; x ^= low
            for lab, m in succ[i].items(): d[lab] = d.get(lab, 0) | m
        row = {}
        for lab, T in d.items():
            if T not in index: index[T] = len(states); states.append(T)
            row[lab] = index[T]
        trans.append(row)
    return trans

def minimize(trans):
    n = len(trans)
    cls = [0] * n; ncls = 1
    while True:
        sig = {}
        new = [0] * n
        for q in range(n):
            key = (cls[q], tuple(sorted((lab, cls[t]) for lab, t in trans[q].items())))
            if key not in sig: sig[key] = len(sig)
            new[q] = sig[key]
        if len(sig) == ncls: break
        cls, ncls = new, len(sig)
    # quotient automaton: count of labelled edges between classes
    mt = [dict() for _ in range(ncls)]
    seen = [False] * ncls
    for q in range(n):
        c = cls[q]
        if seen[c]: continue
        seen[c] = True
        for lab, t in trans[q].items(): mt[c][cls[t]] = mt[c].get(cls[t], 0) + 1
    return mt, cls[0], ncls

def terms(mt, start, N):
    cur = {start: 1}; out = []
    for _ in range(N):
        nxt = {}
        for q, c in cur.items():
            for t, mult in mt[q].items(): nxt[t] = nxt.get(t, 0) + c * mult
        cur = nxt; out.append(sum(cur.values()))
    return out

def bm(seq):
    s = [Fr(x) for x in seq]; C = [Fr(1)]; B = [Fr(1)]; L = 0; m = 1; b = Fr(1)
    for n in range(len(s)):
        d = s[n] + sum(C[i] * s[n - i] for i in range(1, L + 1))
        if d == 0: m += 1; continue
        T = C[:]; coef = d / b
        C = C + [Fr(0)] * (len(B) + m - len(C))
        for i in range(len(B)): C[i + m] -= coef * B[i]
        if 2 * L <= n: L = n + 1 - L; B = T; b = d; m = 1
        else: m += 1
    return L, [-c for c in C[1:L + 1]]

def is_prime(n):
    """Deterministic Miller-Rabin; these bases are exact for n < 3.3 * 10^24."""
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if n % q == 0: return n == q
    d, r = n - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        x = pow(q, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def primes_below(top, count):
    out, n = [], top - 1
    while len(out) < count:
        if is_prime(n): out.append(n)
        n -= 1
    return out

PRIMES = primes_below(1 << 62, 24)          # 24 primes near 2^62: about 1480 bits of CRT room

def bm_mod(seq, p):
    s = [x % p for x in seq]; C = [1]; B = [1]; L = 0; m = 1; b = 1
    for n in range(len(s)):
        d = s[n]
        for i in range(1, L + 1): d += C[i] * s[n - i]
        d %= p
        if d == 0: m += 1; continue
        T = C[:]; coef = d * pow(b, p - 2, p) % p
        C = C + [0] * (len(B) + m - len(C))
        for i in range(len(B)): C[i + m] = (C[i + m] - coef * B[i]) % p
        if 2 * L <= n: L = n + 1 - L; B = T; b = d; m = 1
        else: m += 1
    return L, [(-c) % p for c in C[1:L + 1]]

def crt(res, mods):
    x, M = 0, 1
    for r, mo in zip(res, mods):
        t = ((r - x) * pow(M, -1, mo)) % mo; x += M * t; M *= mo
    return x - M if x > M // 2 else x

def candidate(seq):
    """Candidate recurrence from Berlekamp-Massey modulo 24 primes (about 1480 bits of room),
    rebuilt by CRT.  This only PROPOSES the recurrence; column() then checks it exactly."""
    runs = [(p, bm_mod(seq, p)) for p in PRIMES]
    from collections import Counter
    L = Counter(r[0] for _, r in runs).most_common(1)[0][0]
    good = [(p, r) for p, r in runs if r[0] == L]
    mods = [p for p, _ in good]
    return L, [crt([r[1][i] for _, r in good], mods) for i in range(L)]

def column(k):
    trans = build(k)
    mt, start, m = minimize(trans)
    seq = terms(mt, start, 2 * m + 2)
    L, co = (lambda r: (r[0], [int(c) for c in r[1]]))(bm(seq)) if m <= 120 else candidate(seq)
    N = L + m + 2
    if N > len(seq): seq = terms(mt, start, N)
    proved = all(seq[n] == sum(co[i] * seq[n - 1 - i] for i in range(L)) for n in range(L, N))
    return len(trans), m, L, co, proved, seq

def write(k, dfa, m, L, co, seq, folder):
    import os
    os.makedirs(folder, exist_ok=True)
    with open(os.path.join(folder, 'column_%d.txt' % k), 'w') as f:
        f.write('# A227442 column %d: T(n,%d) = sum_{i=1..%d} c_i T(n-i,%d) for n > %d\n' % (k, k, L, k, L))
        f.write('# minimal DFA states m = %d; recurrence order L = %d (minimal, by Berlekamp-Massey)\n' % (m, L))
        f.write('# checked exactly for n = %d..%d (L + m + 2 terms), which proves it for all n\n' % (L + 1, L + m + 2))
        f.write('# initial terms T(1..%d,%d):\n' % (L, k))
        f.write(','.join(map(str, seq[:L])) + '\n')
        f.write('# signature c_1..c_%d:\n' % L)
        f.write(','.join(map(str, co)) + '\n')

if __name__ == '__main__':
    # usage: python3 prove_columns.py 1,2,3,4,5 [--write]
    #   column 5 takes about 5 minutes; --write regenerates recurrences/column_k.txt
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    for k in [int(x) for x in sys.argv[1].split(',')]:
        dfa, m, L, co, ok, seq = column(k)
        print('k=%d dfa=%d minimal=%d order=%d proved=%s first=%s' % (k, dfa, m, L, ok, seq[:6]), flush=True)
        if ok and '--write' in sys.argv: write(k, dfa, m, L, co, seq, os.path.join(here, 'recurrences'))
