"""Does dropping the column-order constraint ever raise the max number of breaks?
D_free(P,w) = max breaks over ALL strictly increasing chains of rows (no column condition)."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deg import P_of, rows_of, label, predicted_degree
from functools import lru_cache
def D_free(mask, w):
    P = P_of(mask); R = rows_of(w+1)
    @lru_cache(maxsize=None)
    def best(i):
        r = R[i]; c = label(P, r, r, w); m = 0
        for k in range(i+1, len(R)):
            s = R[k]; t = label(P, r, s, w); cs = label(P, s, s, w)
            m = max(m, (0 if c == t == cs else 1) + best(k))
        return m
    return max(best(i) for i in range(len(R)))
mode, W = sys.argv[1], int(sys.argv[2])
masks = range(1 << 16) if mode == 'all' else (lambda g: [g.getrandbits(16) for _ in range(int(mode))])(random.Random(9))
diff = [(m, D_free(m, W), predicted_degree(m, W)) for m in masks]
diff = [x for x in diff if x[1] != x[2]]
print('w=%d %s: D_free != D for %d masks' % (W, mode, len(diff)), diff[:8], flush=True)
