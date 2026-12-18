"""Degree of Hardin's ordered 2x2-indicator counts for an arbitrary predicate P (16-bit mask).
exact_counts: subset-construction count (as in indic.py) for any mask.
predicted_degree: longest path over chains of distinct rows (strictly increasing, columns kept
lex nondecreasing), counting 'breaks' i where NOT (c_i == t_i == c_{i+1}),
c_r = label(r,r), t = label(r, r_next)."""
import itertools, sys
from functools import lru_cache
def P_of(mask):
    return lambda a,b,c,d: (mask >> (8*a+4*b+2*c+d)) & 1
def rows_of(W): return list(itertools.product((0,1), repeat=W))
def label(P, r, s, w): return tuple(P(r[j], r[j+1], s[j], s[j+1]) for j in range(w))
def rel_init(r, w):
    rel = []
    for j in range(w):
        if r[j] > r[j+1]: return None
        rel.append(1 if r[j] < r[j+1] else 0)
    return tuple(rel)
def rel_step(rel, s, w):
    out = []
    for j in range(w):
        if rel[j] == 0:
            if s[j] > s[j+1]: return None
            out.append(1 if s[j] < s[j+1] else 0)
        else: out.append(1)
    return tuple(out)
def exact_counts(mask, w, N):
    P = P_of(mask); R = rows_of(w+1)
    init = [(r, rel_init(r, w)) for r in R if rel_init(r, w) is not None]
    trans = {}
    def delta(S):
        if S not in trans:
            d = {}
            for (r, rel) in S:
                for s in R:
                    if s < r: continue
                    nr = rel_step(rel, s, w)
                    if nr is None: continue
                    d.setdefault(label(P, r, s, w), set()).add((s, nr))
            trans[S] = {k: frozenset(v) for k, v in d.items()}
        return trans[S]
    cur = {frozenset(init): 1}; seq = []
    for _ in range(N):
        nxt = {}
        for S, c in cur.items():
            for T in delta(S).values(): nxt[T] = nxt.get(T, 0) + c
        cur = nxt; seq.append(sum(cur.values()))
    return seq
def poly_degree(seq, skip):
    d = seq[skip:]; k = 0
    while any(d):
        d = [d[i+1]-d[i] for i in range(len(d)-1)]; k += 1
        if len(d) < 3: return None
    return k - 1
def predicted_degree(mask, w):
    P = P_of(mask); R = rows_of(w+1); idx = {r: i for i, r in enumerate(R)}
    @lru_cache(maxsize=None)
    def best(r, rel):          # max breaks in a chain continuing from row r
        c = label(P, r, r, w); m = 0
        for s in R[idx[r]+1:]:
            nr = rel_step(rel, s, w)
            if nr is None: continue
            t = label(P, r, s, w); cs = label(P, s, s, w)
            m = max(m, (0 if (c == t == cs) else 1) + best(s, nr))
        return m
    return max(best(r, rel_init(r, w)) for r in R if rel_init(r, w) is not None)
