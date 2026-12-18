"""Check E(w+1) = 2 E(w) + delta(P) for w >= 2 (all P), and D = E under (T) on a sample."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deg import P_of, predicted_degree
from fullchain import E
from tcond import quiet, T
def delta(mask):
    P = P_of(mask)
    A, Bq = quiet(P, (0,1), (1,0)), quiet(P, (1,1), (0,0))
    if not (A and Bq): return 1
    return (0 if quiet(P, (0,0), (0,1)) else 1) + (0 if quiet(P, (1,0), (1,1)) else 1)
bad = [(m, w) for m in range(1 << 16) for w in (2, 3, 4, 5) if E(m, w+1) != 2*E(m, w) + delta(m)]
print('E recurrence, all 65536 P, w=2..5: failures', len(bad), bad[:5], flush=True)
g = random.Random(21); ms = [m for m in (g.getrandbits(16) for _ in range(1500)) if T(m)]
bad2 = [(m, w) for m in ms for w in (1, 2, 3, 4, 5) if predicted_degree(m, w) != E(m, w)]
print('D = E under (T): %d sampled T-predicates, w=1..5: failures' % len(ms), len(bad2))
