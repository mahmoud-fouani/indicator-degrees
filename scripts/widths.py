import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deg import predicted_degree
sys.setrecursionlimit(100000)
def mask(f): return sum(1 << (8*a+4*b+2*c+d) for a in (0,1) for b in (0,1) for c in (0,1) for d in (0,1) if f(a,b,c,d))
PRED = {
 'sum0': lambda a,b,c,d: a+b+c+d == 0, 'sum1': lambda a,b,c,d: a+b+c+d == 1,
 'sum2': lambda a,b,c,d: a+b+c+d == 2, 'sum3': lambda a,b,c,d: a+b+c+d == 3,
 'le1': lambda a,b,c,d: a+b+c+d <= 1, 'le2': lambda a,b,c,d: a+b+c+d <= 2, 'le3': lambda a,b,c,d: a+b+c+d <= 3,
 'odd': lambda a,b,c,d: (a+b+c+d) % 2 == 1, 'det1': lambda a,b,c,d: a*d-b*c == 1,
 'detnz': lambda a,b,c,d: a*d-b*c != 0,
 'adj': lambda a,b,c,d: a+b+c+d == 2 and not (a == d and b == c and a != b),
 'top_neq': lambda a,b,c,d: a != b,
}
W = int(sys.argv[1])
for name, f in PRED.items():
    row = []
    for w in range(1, W+1):
        row.append(predicted_degree(mask(f), w))
    print('%-6s' % name, row, flush=True)
