# Degrees of Hardin's ordered 2×2-indicator counts

**mahmoud-fouani** · December 2026 · *Developed with Claude (Anthropic); every theorem below is machine-checked in Lean 4.*

## Abstract

R. H. Hardin's OEIS family A227xxx counts the distinct n × w binary arrays that mark which 2 × 2 blocks of an (n+1) × (w+1) binary matrix satisfy a fixed rule P. Many members restrict to matrices whose rows and columns are lexicographically nondecreasing. For those, the counts fitted as polynomials in n, but the fits were never proved and their degrees looked patterned (4, 9, 19, ... and 7, 15, 31, ...). We prove four results.

1. **Growth.** a(n) = Θ(n^D), where D = D_P(w) is the largest number of *breaks* along an admissible chain of rows. This is a finite, explicit quantity.
2. **Doubling lower bound.** D_P(w+1) ≥ 2·D_P(w), so α_P = lim D_P(w)/2^w exists.
3. **Doubling law.** For every rule P satisfying a finite condition (T), D_P(w+1) = 2·D_P(w) + δ_P for all w ≥ 2, with δ_P ∈ {0, 1, 2} explicit. Condition (T) holds for 58,114 of the 65,536 rules.
4. **Nine empirical formulas proved.** Separately, we prove nine of Hardin's "Empirical" formulas exactly: A227161, A227261, A227267, A227330, A227438, A227439, A227747, A227748 and A227749.

For the remaining 7,422 rules the doubling law holds in all our data, and we leave it as a conjecture.

## 1. Setting

- **Rows and order.** A *row* of width w is a binary word of length w+1, ordered lexicographically with the first entry most significant.
- **Labels.** For a rule P : {0,1}⁴ → {0,1} and rows r (top) and s (bottom), label(r, s) ∈ {0,1}^w marks the blocks (r_j, r_{j+1}, s_j, s_{j+1}) that satisfy P.
- **Inputs and outputs.** An *input* is a list of n+1 rows with rows nondecreasing and columns lexicographically nondecreasing. Its *output* is the list of labels of consecutive rows.
- **The count.** a_{P,w}(n) is the number of distinct outputs. This is Hardin's sequence.
- **Chains.** A *chain* is a strictly increasing list of rows. It is *admissible* if, for every pair of adjacent columns, the first row where they differ has 0 on the left.
- **Breaks.** Step r → s is a *break* unless label(r, r) = label(r, s) = label(s, s).
- **D.** D_P(w) is the maximum number of breaks over admissible chains.

## 2. Results

**Theorem 1.** For all P and w there are constants K and N with n^D ≤ K·a(n) and a(n) ≤ K·n^D for every n ≥ N, where D = D_P(w).

*Idea.*
- **Inputs as chains.** An input is an admissible chain with multiplicities, and its output depends only on how many rows fall in each "group" between breaks. That gives O(n^D) outputs.
- **Lower bound.** When every multiplicity is at least 2, the group sizes can be read back from the output. That gives Ω(n^D) distinct outputs.

**Theorem 2.** D_P(w+1) ≥ 2·D_P(w).

*Idea.*
- Take an optimal chain and make it end with the all-ones row.
- Write it twice, once with every row prefixed by 0 and once with every row prefixed by 1.
- The result is admissible, and every break survives in both copies.

**Theorem 3.** Let P satisfy (T). Then D_P(w) = E_P(w), the number of breaks of the chain of *all* rows, and D_P(w+1) = 2·D_P(w) + δ_P for w ≥ 2.

*Ingredients.*
- **Windows.** When the binary counter steps to the next row, each window (r_j, r_{j+1}) either stays or advances along the cycle 00 → 01 → 10 → 11 → 00.
- **Condition (T).** A forward walk around that cycle made only of quiet steps (non-breaking ones) has quiet endpoints.
- **Optimality.** Under (T), every break of any chain contains a break of the all-rows chain between its two rows. Those intervals are disjoint, so no chain beats the all-rows chain.
- **Recurrence.** The all-rows list of width w+1 is two prefixed copies of the width-w list. Counting breaks gives E(w+1) = 2·E(w) + δ_P.

Full proofs are in [`PROOFS.md`](PROOFS.md), and the Lean statements are in [`lean/IndicatorDegrees.lean`](lean/IndicatorDegrees.lean):

| Result | Lean name |
|---|---|
| Theorem 1 | `a_theta` |
| Theorem 2 | `two_mul_D_le` |
| Theorem 3: all-rows chain is optimal | `D_eq_allRows` |
| Theorem 3: doubling law | `doubling_law` |

All four depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`; see [`lean/BUILD.txt`](lean/BUILD.txt).

**Examples.** Degrees by rule:

| Rule | Degree |
|---|---|
| sum = 0, sum ≤ 1, ≤ 2, ≤ 3 | 5·2^(w−2) − 1 |
| exactly two adjacent 1s | 2^(w+1) − 1 |
| odd sum | 2^(w+1) − 2 |
| nonzero determinant | 3·2^(w−1) − 1 |

## 3. The nine OEIS formulas

[`oeis-proofs/`](oeis-proofs/) contains an exact automaton counter and a certificate check.
- **Method.** The output language is recognised by a deterministic automaton with s states, so a(n) satisfies a linear recurrence of order at most s. The difference between a(n) and Hardin's formula therefore vanishes identically once it vanishes on a long enough window. We checked that window with exact integers.
- **Scale.** The largest automaton (A227261) has 2,032 states.
- **Siblings.** Fourteen further members of the family also check out, but contributors to lefttosolve.com had already proved them.

## 4. Open problems

- **Rules failing (T).** Prove the doubling law for the 7,422 rules that fail (T). Here optimal chains can skip rows, which produces α values such as 9/8 and 11/8.
- **Polynomiality.** Prove that a_{P,w}(n) is a polynomial in n (not merely Θ(n^D)) for all P and w.

## 5. Provenance and verification

- **How the work was done.** The conjectures came from computational exploration, and the proofs were developed in a working session with Claude (Anthropic).
- **Machine checks.** Every theorem stated above is checked in Lean 4 (Lean v4.33.1, Mathlib `0df444a360ea`). The doubling-law statistics for rules failing (T) are computational evidence only.
- **Scripts.** Everything is in [`scripts/`](scripts/).
- **A bug found and fixed.** An early sampling bug (one rule sampled repeatedly) was found and corrected. See the note in `PROOFS.md`.

## References

- OEIS A227099–A227751 (R. H. Hardin, 2013), https://oeis.org.
- The Lean community, *Mathlib*, https://github.com/leanprover-community/mathlib4.
