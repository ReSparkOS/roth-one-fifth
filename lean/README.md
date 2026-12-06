# Lean formalization: conditional Roth bridge

This is a **partial, kernel-checked formalization** of the proof in [the paper draft](../conditional-one-fifth.md). It is not a formal proof of the whole conditional implication, and it does not prove Conjecture H.

## Reproduce

Use Lean 4.33.1. From this directory, with Elan and permission to download dependencies:

```sh
lake update
lake exe cache get
lake build ConditionalRothCore
```

Mathlib is pinned to `0df444a360eaa60ab8c11dca51a86af692955474`. The source was checked with `lean --stdin` against an existing compiled Mathlib environment at the pinned manifest revision. The fresh Lake bootstrap above is provided for reproduction; it was not run as part of that check.

## Checked in this file

- Finite weighted Jensen for marker refinement, the algebraic inequality used in Lemma 1.
- Feasible transcript support, an exact bijection between compatible draws and posterior cells, and the small-cell tail bound, including its exponential normalization.
- Isolation of a single translate in the random-copy argument (one geometric identity, not all of Lemma 2).
- Reindexing ordered pairs of representations by a collision shift, and the padded-overlap inclusion for the short sampler slice.
- Positive-semidefinite Cauchy–Schwarz, the restricted square-root capture estimate, and the tail-or-return inequality.
- No-wrap integer arithmetic and individual rank, radius-log and terminal inversion calculations.

`UniformSetH` and `IntegerOneFifth` are Lean definitions of the hypothesis and the intended conclusion. Neither is declared as an axiom or asserted as a theorem. The code uses no proof placeholders or user axioms. Its printed axiom audit is included at the bottom of the source.

## Not yet checked

The full probabilistic specialization of marker refinement, the expectation and entropy parts of random copying, Relative Chang and its radius bound, the application of Raghavan's preparatory sifting lemmas, Fourier extraction, and the complete iteration into `IntegerOneFifth` are not formalized end to end here.

## Paper corrections for the next pass

1. In Relative Chang, with the draft convention `hat μ(χ) = E[conj (χ(x))]`, set the Riesz coefficient `c_j := hat μ_Q(γ_j)` **without** an extra conjugation. The mean of `γ_j` is its Fourier coefficient's conjugate. This gives the needed mean `Re(c_j E[γ_j]) = |hat μ_Q(γ_j)|²`.
2. If the stated version of the regularity estimate requires a strictly positive outer dilation, do not invoke it at zero. For a small translation (t), both the Bohr set and its translate contain the appropriately shrunken Bohr set. Regularity directly gives the same (L^1) translation estimate.
