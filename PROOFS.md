# Degrees of ordered 2x2-indicator counts: proofs

Lean status: Theorems 1, 2 and 3 are formalized in lean/IndicatorDegrees.lean (theorems
`a_theta`, `two_mul_D_le`, `D_eq_allRows`, `doubling_law` in namespace `IndicatorDegrees`); they
compile with axioms [propext, Classical.choice, Quot.sound] only. See lean/BUILD.txt.

## Setting
Fix w >= 1 and a predicate P : {0,1}^4 -> {0,1}. Rows are binary words of length w+1, ordered
lexicographically. For rows r, s let label(r,s) in {0,1}^w with component j = P(r_j, r_{j+1}, s_j, s_{j+1}).
An *input* is an (n+1) x (w+1) binary matrix with rows R_0 <= ... <= R_n and columns lexicographically
nondecreasing; its *output* is the word label(R_0,R_1) label(R_1,R_2) ... label(R_{n-1},R_n) of n letters
(each letter a row of the n x w output array). a(n) = a_{P,w}(n) = number of distinct outputs.

A *chain* is a strictly increasing sequence of rows r_1 < ... < r_k. It is *admissible* if for every
j < w, at the first i with r_i[j] != r_i[j+1] (if any) we have r_i[j] < r_i[j+1].
For a chain put c_i = label(r_i, r_i), t_i = label(r_i, r_{i+1}), and call step i a *break* if NOT
(c_i = t_i = c_{i+1}). B(chain) = number of breaks; D = D_P(w) = max B over admissible chains.

## Lemma 1 (inputs = chains with multiplicities)
Every input is obtained from a unique admissible chain r_1 < ... < r_k and multiplicities L_i >= 1 with
sum L_i = n+1, and every such pair gives an input.
Proof. Group equal consecutive rows. Column pair (j, j+1) is compared at the first row where the two
columns differ; that row lies in the run of the first r_i with r_i[j] != r_i[j+1], so the column
condition is exactly admissibility and does not depend on the L_i. []

The output of (chain, L) is  c_1^{L_1-1} t_1 c_2^{L_2-1} t_2 ... t_{k-1} c_k^{L_k-1}.

## Theorem 1 (growth order)  a_{P,w}(n) = Theta(n^D).
Proof. Fix an admissible chain with B breaks. The non-break steps cut it into B+1 *groups* of
consecutive indices; inside a group all c_i and all t_i between them are one letter g, so the group
contributes g^{S-1}, S = sum of L_i over the group. Hence the output depends only on the group sums
S_1, ..., S_{B+1} (sum n+1):  word = g_1^{S_1-1} T_1 g_2^{S_2-1} T_2 ... g_{B+1}^{S_{B+1}-1},
where T_m is the break step between groups m and m+1, and NOT (g_m = T_m = g_{m+1}).
Upper bound: at most C(n, B) <= n^B tuples (S_m); finitely many chains; so a(n) = O(n^D).
Lower bound: take a chain with B = D and all L_i >= 2, so every exponent S_m - 1 >= 1. Then the
(S_m) are recovered from the word: the first maximal run of the letter g_1 has length S_1 - 1 if
T_1 != g_1, and length S_1 if T_1 = g_1 (then g_2 != g_1 and at least one g_2 follows T_1). Delete
g_1^{S_1-1} T_1 and repeat; the last group takes the remaining length. So distinct tuples with
S_m >= 2|group m| give distinct outputs; there are C(n+1-2k+D, D) >= (n-2k)^D / D! of them. []

Corollary. Whenever a_{P,w} is a polynomial (e.g. verified for each of Hardin's A227xxx entries, and
observed for all 65536 P at w = 2), its degree is exactly D_P(w).

## Theorem 2 (doubling lower bound)  D_P(w+1) >= 2 D_P(w).
Proof. Take an admissible chain C = (r_1, ..., r_k) of width w with B(C) = D_P(w). We may assume
r_k = 11...1: otherwise append 11...1; it is larger than r_k, keeps admissibility (its bits are equal),
and cannot lower B, so the new chain is still optimal.
Form the width-(w+1) chain C* = (0r_1, ..., 0r_k, 1r_1, ..., 1r_k) (prefix one bit). It is strictly
increasing. Admissibility: for column pair (0,1), column 0 is 0^k 1^k and column 1 is (first bits of C)
twice; since r_k starts with 1, the first difference occurs inside the first half where column 0 is 0
and column 1 is 1. For pair (j+1, j+2), j < w, column j+1 and j+2 of C* are columns j and j+1 of C
written twice; if they differ in C the first difference is in the first half with the right sign;
otherwise they are equal throughout. Breaks: component j+1 of a width-(w+1) label of (xr, ys) equals
component j of the width-w label of (r, s), so every break of C is a break in both halves of C*.
Thus B(C*) >= 2 D_P(w). []

Corollary 2. f(w) = D_P(w) / 2^w is nondecreasing and < 2 (a chain has at most 2^{w+1} rows), so
  alpha_P = lim_{w->oo} D_P(w)/2^w exists, 0 <= alpha_P <= 2, and D_P(w) <= alpha_P 2^w for all w.
If D_P(w_0) > 0 for some w_0 then alpha_P >= D_P(w_0)/2^{w_0} > 0.
So D_P(w) = alpha_P 2^w - e_P(w) with e_P(w) >= 0: the "alpha 2^w" part of the conjecture is now a
theorem; what remains open is that e_P(w) is eventually a constant in {0,1,2} (and alpha_P dyadic).

## Theorem 3 (doubling law under condition (T))
Windows. For a row r and block position j put win_j(r) = (r_j, r_{j+1}). The block with windows x
(top) and y (bottom) is *quiet* if p(x) = P(x,y) = p(y), p(x) = P(x,x). Step r -> s is a break iff
some block win_j(r) over win_j(s) is not quiet.
Counter steps. In lexicographic order the successor of x 0 1^m is x 1 0^m. Each window either stays
or advances one step along the cycle 00 -> 01 -> 10 -> 11 -> 00 (the window ending at the flipped bit
does b0 -> b1, the flipped window does 01 -> 10, windows inside 1^m do 11 -> 00).
Condition (T): any forward walk along that cycle whose steps are all quiet has quiet endpoints.
(A finite condition on P; it holds for 58114 of the 65536 predicates.)
E(w) := number of breaks of the chain of all 2^{w+1} rows in lexicographic order (this chain is
admissible: it is the doubling construction iterated from width 0).

(3a) If P satisfies (T) then D_P(w) = E_P(w) for every w.
Proof. D >= E since the all-rows chain is admissible. Conversely let r < s be consecutive rows of
any chain with a break at some block j. Walk from r to s through consecutive rows. If none of those
counter steps were breaks, window j would make a forward walk with quiet steps from win_j(r) to
win_j(s), so by (T) the block win_j(r) over win_j(s) would be quiet, a contradiction. So every break
of the chain contains a break of the all-rows chain between its two rows; these intervals are
disjoint, hence breaks(chain) <= E. []

(3b) For every P and every w >= 2:  E(w+1) = 2 E(w) + delta_P, where, with A = quiet(01,10),
B = quiet(11,00), q_b = quiet(b0,b1):  delta_P = [not q_0] + [not q_1] if A and B, and 1 otherwise.
Proof. The all-rows list of width w+1 is (0-prefixed copy of width-w list) ++ (1-prefixed copy).
Inside each copy a step's new window 0 is constant except at the middle step 01^w -> 10^w, so the
copy has E(w) breaks plus a correction at that middle step; the junction 01^{w+1} -> 10^{w+1} adds
[not (A and B)]. For w >= 2 these corrections are the constants above. []

Corollary (doubling law for (T)-predicates). D_P(w+1) = 2 D_P(w) + delta_P for all w >= 2, with
delta_P in {0,1,2}; equivalently D_P(w) = alpha_P 2^w - delta_P with alpha_P = (D_P(2)+delta_P)/4.

## What is still open, and why the obvious upper-bound argument fails
Splitting a width-(w+1) chain by its first bit into X (first bit 0) and Y (first bit 1): the new
label component 0 is constant except where the second bit switches, so B(X) <= B(X') + 1 and
B(Y) <= B(Y') + 1 (X', Y' = rows with first bit deleted). X' is admissible (a prefix of an
admissible chain), giving B(X) <= D_P(w) + 1. But Y' need not be admissible: column pairs that already
became strict inside X are unconstrained in Y. If Y' were always bounded by D_P(w)+1 we would get
D_P(w+1) <= 2 D_P(w) + 3 and hence 0 <= e_P(w) <= 3 for all w. Computation shows the unconstrained
maximum D_free exceeds D for 1664 predicates at w = 1 and 1746 at w = 2, and for 73 of 3000 random
predicates at w = 3 and 9 of 300 at w = 4, so this step needs a real idea.
(Correction: an earlier version said "none in 3000 at w = 3"; that run sampled one predicate 3000
times because of a seeding bug, now fixed.)
Theorem 3 bypasses this for (T)-predicates. Still open: the 7422 predicates failing (T). In a random
sample, 150 of 355 such predicates still have D = E, while 205 have D > E (optimal chains skip rows);
the doubling law held empirically for all of them, but no proof is known.

## Verification
- Theorem 1's formula vs exact automaton counts: all 65536 P at w = 2, 60 random P at w = 3 (validate.py, exhaust.py).
- Doubling law, empirical: 3000 random P, w = 1..6 (law.py); named predicates to w = 7 (widths.py).
- Append-all-ones step: checked directly, all P at w = 1, 2 and 4000 random at w = 3 (hyp.py, rerun after the seeding fix).
- Theorem 3: closed form of E vs direct count for all P, w = 3..6 (tcond.py); recurrence for all P, w = 2..5 and D = E for 1331 sampled (T)-predicates, w = 1..5 (recur.py).
- D_free vs D: free.py.
