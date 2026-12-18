"""Compare the automaton counts with every term in the OEIS b-files for A227442 and its
columns A227438, A227439, A227440, A227441.  Needs internet access; downloads into ./bfiles/."""
import os, sys, urllib.request
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import prove_columns as pc

def bfile(a):
    os.makedirs(os.path.join(here, 'bfiles'), exist_ok=True)
    path = os.path.join(here, 'bfiles', 'b%d.txt' % a)
    if not os.path.exists(path):
        req = urllib.request.Request('https://oeis.org/A%d/b%d.txt' % (a, a), headers={'User-Agent': 'oeis-check-script'})
        open(path, 'wb').write(urllib.request.urlopen(req, timeout=60).read())
    out = {}
    for line in open(path):
        f = line.split('#')[0].split()
        if len(f) == 2: out[int(f[0])] = int(f[1])
    return out

cols = {}
for k in range(1, 6):
    mt, st, m = pc.minimize(pc.build(k))
    cols[k] = pc.terms(mt, st, 220)
total = bad = 0
B, i = bfile(227442), 1                     # table read by antidiagonals (it is symmetric)
for d in range(1, 30):
    for n in range(1, d + 1):
        k = d + 1 - n
        if i in B and k <= 5:
            total += 1; bad += cols[k][n - 1] != B[i]
        i += 1
for k, a in [(2, 227438), (3, 227439), (4, 227440), (5, 227441)]:
    for n, v in bfile(a).items():
        if n <= 220: total += 1; bad += cols[k][n - 1] != v
print('OEIS terms checked: %d, mismatches: %d' % (total, bad))
