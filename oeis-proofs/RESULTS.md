# Proofs of nine "Empirical" formulas in OEIS (R. H. Hardin, 2013 family A227xxx)

Sequences: number of n X w 0,1 arrays "indicating 2 X 2 subblocks of some larger (n+1) X (w+1)
binary array having property P" [with rows and columns of the latter in lexicographically
nondecreasing order]. Entry (i,j) of the output is 1 iff the 2x2 block at rows i..i+1,
cols j..j+1 of the input has P; a(n) counts distinct output arrays.

## Method (rigorous, computer-assisted)
1. NFA: state = last input row (plus, for ordered variants, for each adjacent column pair
   whether the columns are still equal or already strictly increasing); a transition reads the
   next input row and emits the output row. Row order = lexicographic on rows.
2. Subset construction over output rows gives a DFA with s states; a(n) = u^T M^n 1, so a(n)
   satisfies a linear recurrence of order <= s (minimal polynomial of M), valid for all n >= 0.
3. Let e(n) = a(n) - (Hardin's formula). For a fitted recurrence of order r, e is a linear
   combination of shifts of a, so it satisfies the same order-<=s recurrence; for a fitted
   polynomial of degree d, e satisfies a recurrence of order <= s + d + 1. A sequence
   satisfying a recurrence of order L that vanishes at L consecutive indices vanishes from there on.
4. We computed a(n) exactly (big integers) and checked e(n) = 0 on a window at least that long,
   starting at the formula's stated validity bound. The model reproduces every OEIS data term.

## Results (all hold; none disproved)
| Sequence | w | P | ordered | DFA states s | formula | checked window |
|---|---|---|---|---|---|---|
| A227161 | 2 | sum <= 1 | yes | 16 | degree-4 polynomial, n >= 1 | 26 terms |
| A227261 | 4 | sum <= 2 | yes | 2032 | degree-19 polynomial, n > 9 | 2057 terms |
| A227267 | 4 | sum <= 3 | yes | 408 | degree-19 polynomial, n > 7 | 433 terms |
| A227330 | 3 | two adjacent 1s and two adjacent 0s | yes | 660 | degree-15 polynomial, n > 6 | 681 terms |
| A227438 | 2 | two adjacent 1s and two adjacent 0s | no | 3 | order-3 recurrence | 11 terms |
| A227439 | 3 | two adjacent 1s and two adjacent 0s | no | 14 | order-9 recurrence | 28 terms |
| A227747 | 2 | det = 1 | no | 7 | order-6 recurrence | 18 terms |
| A227748 | 3 | det = 1 | no | 20 | order-13 recurrence | 38 terms |
| A227749 | 4 | det = 1 | no | 60 | order-32 recurrence | 97 terms |

The other 14 members with empirical formulas (A227099, A227121, A227122, A227162, A227259,
A227265, A227266, A227329, A227382, A227554, A227555, A227637, A227638, A227675) also hold by
the same check, but already have accepted Lean proofs on lefttosolve.com.

Reproduce: python3 fetch.py (downloads the OEIS entries), then python3 check.py; indic.py is the exact counter.
