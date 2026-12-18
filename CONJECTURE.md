# A doubling law for the degrees of ordered 2x2-indicator counts

Setting. P: {0,1}^4 -> {0,1} any predicate on 2x2 blocks (65536 choices). a_{P,w}(n) = number of
distinct n x w 0/1 arrays marking which 2x2 blocks of an (n+1) x (w+1) binary matrix satisfy P,
over matrices whose rows and columns are lexicographically nondecreasing (Hardin's OEIS A227xxx family).

Status update: see PROOFS.md. Theorem 1 there proves a(n) = Theta(n^D) with D given by (2);
Theorem 2 proves D(w+1) >= 2 D(w), so alpha_P = lim D(w)/2^w exists. Theorem 3 PROVES the doubling law
(onset w0 = 2, e_P = delta_P in {0,1,2}) for every P satisfying condition (T): 58114 of 65536 predicates.
Still open: the 7422 predicates failing (T).

Original observations:
 (1) a_{P,w}(n) agrees with a polynomial in n for n >= 12 (all 65536 P at w = 2).
 (2) Its degree is d_P(w) = max over chains r_1 < ... < r_k of distinct rows (keeping columns
     ordered) of #{i : not (c_i = t_i = c_{i+1})}, c_i = label(r_i,r_i), t_i = label(r_i,r_{i+1}).
     Exact match with computed degrees: all 65536 P at w = 2, 60 random P at w = 3.

Conjecture (doubling law). For every P there are e_P in {0,1,2} and w_0 <= 3 with
   d_P(w+1) = 2 d_P(w) + e_P  for all w >= w_0,
i.e. d_P(w) = alpha_P 2^w - e_P with alpha_P a dyadic rational. Observed alpha_P:
 1/2, 3/4, 1, 9/8, 5/4, 11/8, 3/2, 2.
Evidence: 3000 random P, w = 1..6: 18 distinct degree sequences, all obey the law, 26 start at w = 3.
Named cases: sum0/sum1/sum3/le1/le2/le3/det1: 5*2^(w-2)-1; sum2, adj: 2^(w+1)-1;
odd: 2^(w+1)-2; detnz: 3*2^(w-1)-1  (checked to w = 7).

Open sub-questions: is w_0 <= 3 always? Is the set of alpha_P exactly the 8 values above?
Does a max-plus / self-similarity argument prove it (rows of length w+1 form a binary tree
under lex order, and a chain splits by first bit)?

Files: deg.py (exact counter + degree formula), validate.py, exhaust.py, widths.py, law.py.
