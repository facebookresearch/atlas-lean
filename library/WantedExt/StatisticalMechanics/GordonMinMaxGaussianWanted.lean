/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gordon's min-max Gaussian comparison inequality

For integers `m, n ≥ 1`, let `X` and `Y` be centered Gaussian random matrices indexed by
`Fin m × Fin n`, with positive semidefinite covariance matrices `SX` and `SY`
(laws `multivariateGaussian 0 SX` and `multivariateGaussian 0 SY`). If
`𝔼[(X_ij - X_ik)²] ≤ 𝔼[(Y_ij - Y_ik)²]` for every row `i` and all `j, k`, and
`𝔼[(X_ij - X_i'k)²] ≥ 𝔼[(Y_ij - Y_i'k)²]` for all rows `i ≠ i'` and all `j, k`, then
`𝔼[min_i max_j X_ij] ≤ 𝔼[min_i max_j Y_ij]`; if moreover `𝔼[X_ij²] = 𝔼[Y_ij²]` for every
`(i, j)`, then `ℙ(⋂_i ⋃_j {X_ij ≥ t_ij}) ≤ ℙ(⋂_i ⋃_j {Y_ij ≥ t_ij})` for every real array
`(t_ij)`, and `ℙ(min_i max_j X_ij ≥ t) ≤ ℙ(min_i max_j Y_ij ≥ t)` for every real `t`. This
extends Slepian's lemma and the Sudakov–Fernique inequality
(`ProbabilityTheory.slepian_gaussian_comparison`,
`ProbabilityTheory.sudakov_fernique_comparison`), which are the single-row case `m = 1`, and
uses the same conventions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.StatisticalMechanics.GordonMinMaxGaussianWanted

/-- **Gordon's min-max Gaussian comparison inequality.** Let `m, n ≥ 1` and let `X`, `Y` be
centered Gaussian random matrices with entries indexed by `(i, j) : Fin m × Fin n`, with positive
semidefinite covariance matrices `SX` and `SY`, so that their laws are
`multivariateGaussian 0 SX` and `multivariateGaussian 0 SY`. Assume
`𝔼[(X_ij - X_ik)²] ≤ 𝔼[(Y_ij - Y_ik)²]` for every row `i` and all `j, k`, and
`𝔼[(X_ij - X_i'k)²] ≥ 𝔼[(Y_ij - Y_i'k)²]` for all rows `i ≠ i'` and all `j, k`. Then:

1. `𝔼[min_i max_j X_ij] ≤ 𝔼[min_i max_j Y_ij]`, with no equal-variance assumption;
2. if in addition `𝔼[X_ij²] = 𝔼[Y_ij²]` for every `(i, j)`, then for every real array `(t_ij)`,
   `ℙ(⋂_i ⋃_j {X_ij ≥ t_ij}) ≤ ℙ(⋂_i ⋃_j {Y_ij ≥ t_ij})`, and for every real `t`,
   `ℙ(min_i max_j X_ij ≥ t) ≤ ℙ(min_i max_j Y_ij ≥ t)`.

Sources:
- [Y. Gordon, "Some inequalities for Gaussian processes and applications", *Israel Journal of
  Mathematics* 50 (1985), 265–289, Theorem 1.1 and
  Corollary 1.2](https://doi.org/10.1007/BF02759761) (not read; unverified).
- [R. Vershynin, *High-Dimensional Probability* (Exercise 7.2.14)][vershynin2018highdimensional]
  (not read; unverified).
- [J.-P. Kahane, "Une inégalité du type de Slepian et Gordon sur les processus gaussiens",
  *Israel Journal of Mathematics* 55 (1986), 109–110](https://doi.org/10.1007/BF02772698)
  (not read; unverified). -/
public theorem_wanted gordon_minMax_gaussian_comparison (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (SX SY : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (hSX : SX.PosSemidef)
    (hSY : SY.PosSemidef)
    (hrow : ∀ (i : Fin m) (j k : Fin n),
      (∫ x, (x (i, j) - x (i, k)) ^ 2 ∂(multivariateGaussian 0 SX)) ≤
        ∫ y, (y (i, j) - y (i, k)) ^ 2 ∂(multivariateGaussian 0 SY))
    (hcross : ∀ i i' : Fin m, i ≠ i' → ∀ j k : Fin n,
      (∫ y, (y (i, j) - y (i', k)) ^ 2 ∂(multivariateGaussian 0 SY)) ≤
        ∫ x, (x (i, j) - x (i', k)) ^ 2 ∂(multivariateGaussian 0 SX)) :
    let μX := multivariateGaussian 0 SX
    let μY := multivariateGaussian 0 SY
    let minMax (x : EuclideanSpace ℝ (Fin m × Fin n)) : ℝ := ⨅ i : Fin m, ⨆ j : Fin n, x (i, j)
    (∫ x, minMax x ∂μX) ≤ (∫ y, minMax y ∂μY) ∧
      ((∀ (i : Fin m) (j : Fin n), (∫ x, x (i, j) ^ 2 ∂μX) = ∫ y, y (i, j) ^ 2 ∂μY) →
        (∀ t : Fin m → Fin n → ℝ,
          μX {x | ∀ i, ∃ j, t i j ≤ x (i, j)} ≤ μY {y | ∀ i, ∃ j, t i j ≤ y (i, j)}) ∧
        ∀ t : ℝ, μX {x | t ≤ minMax x} ≤ μY {y | t ≤ minMax y})

end WantedExt.StatisticalMechanics.GordonMinMaxGaussianWanted
