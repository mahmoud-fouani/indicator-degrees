"""Hypothesis H(P,w): some chain achieving the max number of breaks D_P(w) contains a row whose
first bit is 1. Needed for the lower bound D_P(w+1) >= 2 D_P(w) + j."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deg import P_of, rows_of, label, rel_init, rel_step, predicted_degree
from functools import lru_cache
sys.setrecursionlimit(100000)
NEG = -10**9
def D_with_one(mask, w):
    P = P_of(mask); R = rows_of(w+1); idx = {r: i for i, r in enumerate(R)}
    @lru_cache(maxsize=None)
    def best(r, rel, seen1):
        c = label(P, r, r, w); m = 0 if seen1 else NEG
        for s in R[idx[r]+1:]:
            nr = rel_step(rel, s, w)
            if nr is None: continue
            t = label(P, r, s, w); cs = label(P, s, s, w)
            m = max(m, (0 if c == t == cs else 1) + best(s, nr, seen1 or s[0] == 1))
        return m
    return max(best(r, rel_init(r, w), r[0] == 1) for r in R if rel_init(r, w) is not None)
mode, W = sys.argv[1], int(sys.argv[2])
masks = range(1 << 16) if mode == 'all' else (lambda g: [g.getrandbits(16) for _ in range(int(mode))])(random.Random(5))
fail = []
for m in masks:
    if D_with_one(m, W) != predicted_degree(m, W): fail.append(m)
print('w=%d masks=%s: H fails for %d' % (W, mode, len(fail)), fail[:10], flush=True)
