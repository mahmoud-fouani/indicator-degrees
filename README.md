# indicator-degrees

This repository has machine-checked results on R. H. Hardin's OEIS family A227xxx, which counts 2×2-subblock indicator arrays.

- [`NOTE.md`](NOTE.md): the write-up, covering results, proof ideas and open problems.
- [`PROOFS.md`](PROOFS.md): full written proofs.
- [`lean/IndicatorDegrees.lean`](lean/IndicatorDegrees.lean): Lean 4 formalization of Theorems 1–3. It has no `sorry` and only the standard axioms.
- [`oeis-proofs/`](oeis-proofs/): proofs of nine empirical OEIS formulas (A227161, A227261, A227267, A227330, A227438, A227439, A227747, A227748, A227749).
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
