"""Condition (T): along the window cycle 00->01->10->11->00, any forward walk whose every step is
'quiet' (p(x) = P(x,y) = p(y), x on top) has quiet endpoints. Under (T), D = E.
Closed form for w >= 3:  E = 2^w * [(b0+b1)/2 + (c0+c1+g0+g1)/4] - (g0+g1) + [c or d]."""
import sys, os, random, collections
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deg import P_of, predicted_degree
from fullchain import E
CYC = [(0,0),(0,1),(1,0),(1,1)]
def quiet(P, x, y): return P(*x, *x) == P(*x, *y) == P(*y, *y)
def T(mask):
    P = P_of(mask)
    for i in range(4):
        ok = True
        for k in range(1, 8):
            a, b = CYC[(i+k-1) % 4], CYC[(i+k) % 4]
            ok = ok and quiet(P, a, b)
            if ok and not quiet(P, CYC[i], CYC[(i+k) % 4]): return False
    return True
def E_formula(mask, w):
    P = P_of(mask); beta = lambda x, y: 0 if quiet(P, x, y) else 1
    b0, b1, c, d = beta((0,0),(0,1)), beta((1,0),(1,1)), beta((0,1),(1,0)), beta((1,1),(0,0))
    c0, c1 = b0 | c, b1 | c
    g0, g1 = b0 | c | d, b1 | c | d
    return F(2**w) * (F(b0 + b1, 2) + F(c0 + c1 + g0 + g1, 4)) - (g0 + g1) + (c | d)
if __name__ == '__main__':
    bad = sum(1 for m in range(1 << 16) for w in (3,4,5,6) if E(m, w) != E_formula(m, w))
    print('E closed form vs direct count, all 65536 P, w=3..6: mismatches', bad, flush=True)
    nT = sum(T(m) for m in range(1 << 16)); print('P satisfying (T):', nT, 'of 65536', flush=True)
    g = random.Random(11); ms = [g.getrandbits(16) for _ in range(3000)]
    tab = collections.Counter()
    for m in ms:
        for w in (3, 4):
            tab[(T(m), w, predicted_degree(m, w) == E(m, w))] += 1
    print('(T, w, D==E) counts on 3000 random P:', sorted(tab.items()))
