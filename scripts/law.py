import sys, os, random, collections
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deg import predicted_degree
sys.setrecursionlimit(100000)
random.seed(int(sys.argv[2])); W = int(sys.argv[3])
masks = range(1 << 16) if sys.argv[1] == 'all' else [random.getrandbits(16) for _ in range(int(sys.argv[1]))]
seqs = collections.Counter(); viol = []
for m in masks:
    d = tuple(predicted_degree(m, w) for w in range(1, W+1))
    seqs[d] += 1
    # doubling law: d(w+1)+e = 2(d(w)+e) with the same e from w=2 on
    es = {2*d[i] - d[i+1] for i in range(1, W-1)}
    if len(es) != 1: viol.append((m, d))
print('distinct degree sequences:', len(seqs))
for d, c in sorted(seqs.items(), key=lambda x: -x[1]):
    e = 2*d[1]-d[2] if len(d) > 2 else None
    print(c, d, ' alpha=d(w)+... ', F(d[-1] + (d[-1]*2 - d[-1] if False else 0)) if False else '', 'e=%s' % (d[-1]*2 - (2*d[-1]) if False else (2*d[-2]-d[-1])))
print('masks violating the doubling law from w=2:', len(viol), viol[:10])
