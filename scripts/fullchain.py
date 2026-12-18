"""E(P,w) = breaks of the chain of ALL rows in lex order (always admissible). Compare with D."""
import sys, os, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deg import P_of, rows_of, label, predicted_degree
sys.setrecursionlimit(100000)
def E(mask, w):
    P = P_of(mask); R = rows_of(w+1); n = 0
    for r, s in zip(R, R[1:]):
        c, t, cs = label(P, r, r, w), label(P, r, s, w), label(P, s, s, w)
        if not (c == t == cs): n += 1
    return n
if __name__ == '__main__':
  mode, Ws = sys.argv[1], [int(x) for x in sys.argv[2].split(',')]
  masks = range(1 << 16) if mode == 'all' else (lambda g: [g.getrandbits(16) for _ in range(int(mode))])(random.Random(3))
  for w in Ws:
    gap = collections.Counter()
    for m in masks: gap[predicted_degree(m, w) - E(m, w)] += 1
    print('w=%d: distribution of D - E:' % w, sorted(gap.items()), flush=True)
