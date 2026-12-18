"""Exact counts for Hardin's 'n X w 0,1 arrays indicating 2 X 2 subblocks of some larger
(n+1) X (w+1) binary array having property P [, with rows and columns of the latter in
lexicographically nondecreasing order]'.  NFA over output rows, determinized by subsets."""
import itertools, json, sys
PRED = {
 'det1':    lambda a,b,c,d: a*d-b*c == 1,
 'detnz':   lambda a,b,c,d: a*d-b*c != 0,
 'adj':     lambda a,b,c,d: (a+b+c+d)==2 and not (a==d and b==c and a!=b),
 'sum0':    lambda a,b,c,d: a+b+c+d == 0,
 'sum1':    lambda a,b,c,d: a+b+c+d == 1,
 'sum2':    lambda a,b,c,d: a+b+c+d == 2,
 'le1':     lambda a,b,c,d: a+b+c+d <= 1,
 'le2':     lambda a,b,c,d: a+b+c+d <= 2,
 'le3':     lambda a,b,c,d: a+b+c+d <= 3,
 'odd':     lambda a,b,c,d: (a+b+c+d) % 2 == 1,
}
def build(w, pred, ordered):
    P = PRED[pred]; W = w + 1
    rows = list(itertools.product((0,1), repeat=W))
    def label(r, s):
        return tuple(int(P(r[j], r[j+1], s[j], s[j+1])) for j in range(w))
    # NFA state: (row, colrel) ; colrel[j] in {0: equal so far, 1: already less} for columns j,j+1
    def init_states():
        out=[]
        for r in rows:
            if ordered:
                rel=[]
                ok=True
                for j in range(w):
                    if r[j] > r[j+1]: ok=False;break
                    rel.append(1 if r[j] < r[j+1] else 0)
                if ok: out.append((r, tuple(rel)))
            else: out.append((r, ()))
        return out
    def steps(st):
        r, rel = st
        for s in rows:
            if ordered:
                if s < r: continue          # rows nondecreasing (lexicographic, tuples)
                nrel=[]; ok=True
                for j in range(w):
                    if rel[j]==0:
                        if s[j] > s[j+1]: ok=False; break
                        nrel.append(1 if s[j] < s[j+1] else 0)
                    else: nrel.append(1)
                if not ok: continue
                yield label(r,s), (s, tuple(nrel))
            else:
                yield label(r,s), (s, ())
    return init_states(), steps
def count(w, pred, ordered, N):
    init, steps = build(w, pred, ordered)
    trans = {}
    def delta(S):
        if S in trans: return trans[S]
        d = {}
        for st in S:
            for lab, t in steps(st): d.setdefault(lab, set()).add(t)
        trans[S] = {lab: frozenset(v) for lab, v in d.items()}
        return trans[S]
    cur = {frozenset(init): 1}; seq = []
    for n in range(1, N+1):
        nxt = {}
        for S, c in cur.items():
            for lab, T in delta(S).items(): nxt[T] = nxt.get(T, 0) + c
        cur = nxt; seq.append(sum(cur.values()))
    # close the reachable DFA to get its size s
    seen = set(); stack = [frozenset(init)]
    while stack:
        S = stack.pop()
        if S in seen: continue
        seen.add(S); stack.extend(delta(S).values())
    return seq, len(seen)
if __name__ == '__main__':
    w, pred, ordered, N = int(sys.argv[1]), sys.argv[2], sys.argv[3]=='1', int(sys.argv[4])
    seq, s = count(w, pred, ordered, N)
    print(json.dumps({'seq': seq, 'dfa_states': s}))
