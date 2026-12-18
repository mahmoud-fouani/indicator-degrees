import json, re, sys
from fractions import Fraction as F
import os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indic import count
fam = json.load(open(os.path.join(HERE, 'family.json')))
CASES = {'227261':(4,'le2',1),'227267':(4,'le3',1),'227749':(4,'det1',0),'227099':(2,'sum2',1),'227121':(2,'sum0',1),'227122':(3,'sum0',1),'227161':(2,'le1',1),
 '227162':(3,'le1',1),'227259':(2,'le2',1),'227265':(2,'le3',1),'227266':(3,'le3',1),'227329':(2,'adj',1),
 '227330':(3,'adj',1),'227382':(3,'sum1',1),'227438':(2,'adj',0),'227439':(3,'adj',0),'227554':(2,'detnz',1),
 '227555':(3,'detnz',1),'227637':(2,'det1',1),'227638':(3,'det1',1),'227675':(2,'odd',1),'227747':(2,'det1',0),
 '227748':(3,'det1',0)}
def parse(f):
    m = re.search(r'Empirical:\s*a\(n\)\s*=\s*(.*?)(?:\s+for\s+n\s*>\s*(\d+))?\.?\s*$', f)
    if not m: return None
    rhs, start = m.group(1).strip().rstrip('.'), int(m.group(2)) if m.group(2) else None
    if 'a(n-' in rhs:
        coef = {}
        for sgn, c, k in re.findall(r'([+-]?)\s*(\d*)\s*\*?\s*a\(n-(\d+)\)', rhs.replace(' ', '')):
            v = int(c) if c else 1; coef[int(k)] = -v if sgn == '-' else v
        return ('rec', coef, start)
    poly = {}
    s = rhs.replace(' ', '')
    terms = re.findall(r'([+-]?)(\(\d+/\d+\)|\d+)(\*n(?:\^\d+)?)?', s)
    for sgn, c, npart in terms:
        c = c.strip('()'); v = F(c)
        if sgn == '-': v = -v
        e = 0 if not npart else (int(npart.split('^')[1]) if '^' in npart else 1)
        poly[e] = poly.get(e, 0) + v
    return ('poly', poly, start)
for a, (w, p, o) in sorted(CASES.items()):
    r = fam[a]; off = int(str(r.get('offset', '1')).split(',')[0])
    data = [int(x) for x in r['data'].split(',')]
    fs = [f for f in r.get('formula', []) if f.startswith('Empirical: a(n)')]
    if not fs: print('A'+a, 'no parsable empirical formula'); continue
    form = parse(fs[0])
    # model gives a(1..N); compute s first with small N
    _, s = count(w, p, o, 3)
    if form[0] == 'rec':
        order = max(form[1]); start = form[2] if form[2] is not None else order   # holds for n > start
        need = start + s + order + 5
    else:
        d = max(form[1]); start = form[2] if form[2] is not None else 0
        need = start + s + d + 6
    seq, s = count(w, p, o, need)
    A = {n: seq[n-1] for n in range(1, len(seq)+1)}
    if off == 0: A[0] = data[0]
    dmatch = all(A[off+i] == data[i] for i in range(len(data)) if off+i in A)
    bad = []
    if form[0] == 'rec':
        co = form[1]; order = max(co)
        rng = [n for n in range(start+1, need+1) if n-order >= min(A)]
        for n in rng:
            if A[n] != sum(c*A[n-k] for k, c in co.items()): bad.append(n)
        window = len(rng)
    else:
        po = form[1]; rng = [n for n in range(max(start+1, min(A)), need+1)]
        for n in rng:
            if F(A[n]) != sum(c * F(n)**e for e, c in po.items()): bad.append(n)
        window = len(rng)
    print('A'+a, 'w=%d %s ord=%d' % (w, p, o), 'data_ok' if dmatch else 'DATA_MISMATCH', 's=%d' % s, form[0], 'start>%s' % start,
          'window=%d' % window, ('FAILS at n=%s' % bad[:6]) if bad else 'holds on window', flush=True)
