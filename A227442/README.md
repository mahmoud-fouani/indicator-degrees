# A227442: proved column recurrences

[A227442](https://oeis.org/A227442) (R. H. Hardin) is the table T(n,k) = number of n X k 0,1 arrays
indicating the 2 X 2 subblocks of some (n+1) X (k+1) binary array that have two adjacent 1's and
two adjacent 0's. Hardin gave empirical recurrences for columns 1 to 3. This folder proves those and
gives the minimal linear recurrence of columns 4 and 5, which had none in the OEIS.

| k | column | minimal DFA states m | order L of the minimal recurrence | status |
|---|---|---|---|---|
| 1 | [A000079](https://oeis.org/A000079) | 1 | 1 | proved, matches 2^n |
| 2 | [A227438](https://oeis.org/A227438) | 3 | 3 | proved, matches Hardin's formula |
| 3 | [A227439](https://oeis.org/A227439) | 14 | 9 | proved, matches Hardin's formula |
| 4 | [A227440](https://oeis.org/A227440) | 103 | 48 | proved, new |
| 5 | [A227441](https://oeis.org/A227441) | 2123 | 596 | proved, new |
| 6 | (in the table only) | 151657 | not computed | out of reach (see below) |

Each recurrence, with its initial terms, is in `recurrences/column_k.txt`.

## Why these are proofs
1. Reading the (n+1) X (k+1) array row by row, the indicator array is the output of a nondeterministic
   automaton whose states are the 2^(k+1) possible rows. T(n,k) is the number of distinct output words
   of length n, i.e. the number of words of length n accepted by its subset-construction DFA.
2. After minimization the DFA has m states, so T(n,k) = u^T A^n v for an m X m matrix A and the column
   satisfies a linear recurrence of order at most m (transfer-matrix method).
3. Berlekamp-Massey proposes the minimal recurrence, of order L. The residual
   b(n) = T(n,k) - sum c_i T(n-i,k) is again of the form u'^T A^n v', so it also has linear complexity
   at most m; it is therefore identically 0 once it is 0 on m consecutive values. `prove_columns.py`
   checks it in exact integer arithmetic for n = L+1 .. L+m+2.

The modular Berlekamp-Massey and CRT step only proposes the coefficients; the exact check in step 3 is
the proof, so an error there would make the check fail rather than give a false result.

## Reproduce
    python3 prove_columns.py 1,2,3,4,5 --write   # about 5 minutes, mostly column 5
    python3 check_oeis.py                        # compares with all OEIS b-file terms (needs internet)

`check_oeis.py` compares the counts with every term of the b-files of A227442, A227438, A227439,
A227440 and A227441: 546 terms, no mismatches.

## Column 6
Its minimal DFA has 151657 states. The exact check would need about 150000 terms of several hundred
thousand digits each, which is far beyond what a single machine can do here, and the resulting
recurrence (thousands of huge coefficients) would not be usable as an OEIS signature anyway.
