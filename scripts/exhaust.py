import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deg import exact_counts, poly_degree, predicted_degree
bad = 0; dist = collections.Counter(); nonpoly = 0
for m in range(1 << 16):
    seq = exact_counts(m, 2, 40)
    e = poly_degree(seq, 12)
    if e is None: nonpoly += 1; continue
    p = predicted_degree(m, 2); dist[e] += 1
    if e != p: bad += 1
print('w=2 all 65536 masks: mismatches', bad, '| not polynomial by n=12..40:', nonpoly, '| degree distribution', sorted(dist.items()))
