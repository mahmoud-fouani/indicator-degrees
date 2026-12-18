# indicator-degrees

This repository has machine-checked results on R. H. Hardin's OEIS family A227xxx, which counts 2×2-subblock indicator arrays.

- [`NOTE.md`](NOTE.md): the write-up, covering results, proof ideas and open problems.
- [`PROOFS.md`](PROOFS.md): full written proofs.
- [`lean/IndicatorDegrees.lean`](lean/IndicatorDegrees.lean): Lean 4 formalization of Theorems 1–3. It has no `sorry` and only the standard axioms.
- [`A227442/`](A227442/): proved minimal linear recurrences for columns 1 to 5 of the table A227442 (orders 1, 3, 9, 48, 596), with the exact check and a comparison against all OEIS b-file terms.
- [`oeis-proofs/`](oeis-proofs/): earlier one-off checks of nine empirical formulas from several unrelated Hardin tables. Superseded by the table-level folder above.
- [`scripts/`](scripts/): the computations behind the conjectures and checks.

## Build the Lean proofs

```
lake exe cache get
lake build
```

This uses Lean v4.33.1 and Mathlib `0df444a360ea`, pinned in `lean-toolchain` and `lakefile.lean`.

## Rerun the OEIS checks

```
cd oeis-proofs && python3 fetch.py && python3 check.py
```

The work was developed with Claude (Anthropic); see NOTE.md §5.
