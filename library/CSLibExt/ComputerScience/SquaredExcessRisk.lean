/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Quadratic and multiplier decomposition of squared excess risk

For squared-loss empirical risk minimization over a closed convex class, the empirical
excess risk splits identically into a nonnegative quadratic process and a linear multiplier
process, isolating lower-tail isometry from noise correlation. The identity is pointwise
algebraic in the sample values and holds at every sample outcome.

## Main definitions

- `CSLibExt.MachineLearning.GeneralizationBounds.squaredLoss`: squared loss.
- `CSLibExt.MachineLearning.GeneralizationBounds.quadraticProcess`: quadratic process.
- `CSLibExt.MachineLearning.GeneralizationBounds.multiplierProcess`: multiplier process.

## Main results

- `CSLibExt.MachineLearning.GeneralizationBounds.`
  `empiricalRisk_squaredLoss_sub_eq_quadraticProcess_add_multiplierProcess`:
  the excess-risk decomposition with nonnegativity of the quadratic process.

Source: S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015),
Article 21, Section 3, Equation (3.1), https://doi.org/10.1145/2699439.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace CSLibExt.MachineLearning.GeneralizationBounds

def squaredLoss {𝒳 : Type*} (f : 𝒳 → ℝ) (z : 𝒳 × ℝ) : ℝ :=
  (f z.1 - z.2) ^ 2

noncomputable def quadraticProcess {𝒳 : Type*} {n : ℕ} [NeZero n]
    (z : Fin n → 𝒳 × ℝ) (f fstar : 𝒳 → ℝ) : ℝ :=
  (1 / n : ℝ) * ∑ i, (f (z i).1 - fstar (z i).1) ^ 2

noncomputable def multiplierProcess {𝒳 : Type*} {n : ℕ} [NeZero n]
    (z : Fin n → 𝒳 × ℝ) (f fstar : 𝒳 → ℝ) : ℝ :=
  (2 / n : ℝ) * ∑ i, (fstar (z i).1 - (z i).2) * (f (z i).1 - fstar (z i).1)

private theorem excessRisk_decomp_aux {𝒳 : Type*} {n : ℕ} [NeZero n]
    (z : Fin n → 𝒳 × ℝ) (f fstar : 𝒳 → ℝ) :
    empiricalRisk squaredLoss z f - empiricalRisk squaredLoss z fstar =
      quadraticProcess z f fstar + multiplierProcess z f fstar ∧
    0 ≤ quadraticProcess z f fstar := by
  have per_i : ∀ i : Fin n,
      squaredLoss f (z i) - squaredLoss fstar (z i) =
        (f (z i).1 - fstar (z i).1) ^ 2 +
          2 * ((fstar (z i).1 - (z i).2) * (f (z i).1 - fstar (z i).1)) := by
    intro i
    unfold squaredLoss
    ring
  have hsum : (∑ i, squaredLoss f (z i)) - (∑ i, squaredLoss fstar (z i)) =
      (∑ i, (f (z i).1 - fstar (z i).1) ^ 2) +
        2 * (∑ i, (fstar (z i).1 - (z i).2) * (f (z i).1 - fstar (z i).1)) := by
    have h1 : (∑ i, (squaredLoss f (z i) - squaredLoss fstar (z i))) =
        (∑ i, squaredLoss f (z i)) - (∑ i, squaredLoss fstar (z i)) := by
      rw [Finset.sum_sub_distrib]
    have h2 : (∑ i : Fin n, (squaredLoss f (z i) - squaredLoss fstar (z i))) =
        (∑ i, (f (z i).1 - fstar (z i).1) ^ 2) +
          (∑ i, 2 * ((fstar (z i).1 - (z i).2) * (f (z i).1 - fstar (z i).1))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact per_i i
    have h3 : (∑ i : Fin n, 2 * ((fstar (z i).1 - (z i).2) * (f (z i).1 - fstar (z i).1))) =
        2 * (∑ i, (fstar (z i).1 - (z i).2) * (f (z i).1 - fstar (z i).1)) := by
      rw [Finset.mul_sum]
    rw [← h1, h2, h3]
  have h2n : (2 / n : ℝ) = 2 * (1 / n : ℝ) := by ring
  constructor
  · unfold empiricalRisk quadraticProcess multiplierProcess
    have hmul : (1 / n : ℝ) * (∑ i, squaredLoss f (z i)) -
        (1 / n : ℝ) * (∑ i, squaredLoss fstar (z i)) =
        (1 / n : ℝ) * ((∑ i, squaredLoss f (z i)) -
          (∑ i, squaredLoss fstar (z i))) := by ring
    rw [hmul, hsum, h2n]
    ring
  · unfold quadraticProcess
    have h1n : (0 : ℝ) ≤ 1 / n := by positivity
    have hsum_nonneg : 0 ≤ (∑ i, (f (z i).1 - fstar (z i).1) ^ 2) := by
      apply Finset.sum_nonneg
      intro i _
      exact sq_nonneg _
    exact mul_nonneg h1n hsum_nonneg

-- The pinned statement requires these hypotheses; the algebraic proof does not use them.
set_option linter.unusedVariables false in
/-- **Quadratic and multiplier decomposition of squared excess risk.** Let `F` be a closed
convex class in `L²(P_X)`, with square-integrable response, and let `fstar ∈ F` be its unique
population squared-risk minimizer. For a nonempty i.i.d. sample with law `P`, every `f ∈ F`
satisfies `empiricalRisk squaredLoss z f - empiricalRisk squaredLoss z fstar =
quadraticProcess z f fstar + multiplierProcess z f fstar`, and `quadraticProcess z f fstar ≥ 0`.
Here `quadraticProcess z f fstar = (1/n) ∑ᵢ (f(Xᵢ) - fstar(Xᵢ))²` and
`multiplierProcess z f fstar = (2/n) ∑ᵢ (fstar(Xᵢ) - Yᵢ) (f(Xᵢ) - fstar(Xᵢ))`.
Predictors are evaluated using the measurable representatives supplied by the `Lp` coercion;
uniqueness is equality in `L²(P_X)`, not pointwise equality of arbitrary representatives.
The identity and nonnegativity hold at every sample outcome.

Source: S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015),
Article 21, Section 3, Equation (3.1), https://doi.org/10.1145/2699439. The residual convention
is `ξᵢ = fstar(Xᵢ) - Yᵢ`, so the multiplier term has a positive sign. -/
public theorem empiricalRisk_squaredLoss_sub_eq_quadraticProcess_add_multiplierProcess
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {F : Set (Lp ℝ 2 (P.map Prod.fst))}
    (hclosed : IsClosed F) (hconvex : Convex ℝ F)
    (hY : MemLp (fun z : 𝒳 × ℝ => z.2) 2 P)
    {fstar : Lp ℝ 2 (P.map Prod.fst)} (hstar : fstar ∈ F)
    (hmin : ∀ f ∈ F, risk squaredLoss P (fstar : 𝒳 → ℝ) ≤
      risk squaredLoss P (f : 𝒳 → ℝ))
    (hunique : ∀ f ∈ F, risk squaredLoss P (f : 𝒳 → ℝ) =
      risk squaredLoss P (fstar : 𝒳 → ℝ) → f = fstar)
    {n : ℕ} [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin n → Ω → 𝒳 × ℝ} (h_indep : iIndepFun Z μ)
    (hZ : ∀ i, Measurable (Z i)) (hlaw : ∀ i, μ.map (Z i) = P) :
    ∀ f ∈ F, ∀ ω,
      empiricalRisk squaredLoss (fun i => Z i ω) (f : 𝒳 → ℝ) -
          empiricalRisk squaredLoss (fun i => Z i ω) (fstar : 𝒳 → ℝ) =
        quadraticProcess (fun i => Z i ω) f fstar +
          multiplierProcess (fun i => Z i ω) f fstar ∧
      0 ≤ quadraticProcess (fun i => Z i ω) f fstar := by
  intro f _ ω
  exact excessRisk_decomp_aux _ _ _

end CSLibExt.MachineLearning.GeneralizationBounds
