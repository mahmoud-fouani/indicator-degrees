import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deg import exact_counts, poly_degree, predicted_degree
random.seed(1)
for w, trials, N in ((2, 400, 45), (3, 60, 60)):
    ok = bad = undecided = 0
    for _ in range(trials):
        m = random.getrandbits(16)
        e = poly_degree(exact_counts(m, w, N), 12)
        p = predicted_degree(m, w)
        if e is None: undecided += 1
        elif e == p: ok += 1
        else: bad += 1; print('MISMATCH w=%d mask=%d exact=%d predicted=%d' % (w, m, e, p))
    print('w=%d: agree %d, disagree %d, undecided %d' % (w, ok, bad, undecided), flush=True)
