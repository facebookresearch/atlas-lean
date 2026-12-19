/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.QuadraticFormHyperplane

/-!
# The global minimum-variance portfolio

For finitely many assets, at least one, with real positive definite covariance matrix `S`,
minimize the portfolio variance `wᵀ S w` over real weights summing to one. Short sales are allowed
and there is no target-return constraint. For `C = 1ᵀ S⁻¹ 1`, the portfolio `S⁻¹ 1 / C` is the
unique minimizer and its variance is `1 / C`. This is the all-ones, level-one case of
`Matrix.PosDef.quadForm_min_on_dotProduct_eq`.

## References

* Robert C. Merton, *An Analytic Derivation of the Efficient Portfolio Frontier*,
  The Journal of Financial and Quantitative Analysis 7(4) (1972), 1851–1872,
  § II, p. 1855, discussion following equation (13), for the weights and minimum variance.
  The direct budget-only proof does not require any assumption on expected returns.
  <https://www.jstor.org/stable/2329621>
-/

@[expose] public section

namespace MathlibExt.Probability.Finance.MeanVariancePortfolio

open Matrix
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence (quadForm)

/-- **Global minimum-variance weights.** For a finite asset index type with decidable equality
 and a real square covariance matrix `S`, normalize `S⁻¹ 1` by `C = 1ᵀ S⁻¹ 1`, where `1` is the
 all-ones vector. The formula is total: it gives the zero vector when `C = 0`, including for an
 empty asset set or a singular `S` (whose matrix inverse is zero). For a nonempty asset set and
 positive definite `S`, `C > 0`.

 See Robert C. Merton, *An Analytic Derivation of the Efficient Portfolio Frontier*, § II,
 p. 1855, the minimum-variance weights following equation (13). -/
noncomputable def globalMinVariancePortfolio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : ι → ℝ :=
  let z := S⁻¹ *ᵥ (1 : ι → ℝ)
  ((1 : ι → ℝ) ⬝ᵥ z)⁻¹ • z

/-- **The global minimum-variance portfolio.** For a finite, nonempty asset index type with
 decidable equality and a real positive definite covariance matrix `S`, the denominator
 `C = 1ᵀ S⁻¹ 1` is positive. The weights `w* = S⁻¹ 1 / C` sum to one and have variance
 `1 / C`. Every real weight vector `w` summing to one has variance `wᵀ S w` at least that of
 `w*`, with equality exactly when `w = w*`. Short sales are allowed, and no expected-return
 constraint is imposed.

 See Robert C. Merton, *An Analytic Derivation of the Efficient Portfolio Frontier*, § II,
 p. 1855, following equation (13), for the formula and minimum variance. -/
theorem global_min_variance_portfolio {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let C := (1 : ι → ℝ) ⬝ᵥ (S⁻¹ *ᵥ 1)
    let wStar := globalMinVariancePortfolio S
    0 < C ∧ (∑ i, wStar i) = 1 ∧ quadForm S wStar = C⁻¹ ∧
      ∀ w : ι → ℝ, (∑ i, w i) = 1 →
        quadForm S wStar ≤ quadForm S w ∧ (quadForm S w = quadForm S wStar ↔ w = wStar) := by
  have hOne : (1 : ι → ℝ) ≠ 0 := one_ne_zero
  simpa only [globalMinVariancePortfolio, one_div, one_pow, one_dotProduct] using
    hS.quadForm_min_on_dotProduct_eq hOne 1

end MathlibExt.Probability.Finance.MeanVariancePortfolio
