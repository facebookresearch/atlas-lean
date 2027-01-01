/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomMatrix.SubexponentialEntries

/-!
# Tests for the norm of a random matrix with independent sub-exponential entries

Independent measurable entries that are centred and take values in `[-1, 1]` are sub-Gaussian by
Hoeffding's lemma, hence sub-exponential, so the bound applies to them: with one constant `K` for
all dimensions, `‖Xᵀ u‖² ≤ K² max(n, p) ‖u‖²` for every `u` outside an event of probability at most
`(n + p)⁻¹ + (n p)⁻¹`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.RandomMatrix
open scoped NNReal

namespace MathlibExtTest.Probability.RandomMatrix.SubexponentialEntries

/-- Random matrices with independent, centred entries in `[-1, 1]`, through Hoeffding's lemma
(`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) and
`HasSubgaussianMGF.hasSubexponentialMGF`, with `δ = 1`. -/
example : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n p : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Fin n × Fin p → Ω → ℝ), iIndepFun X μ →
    (∀ e, Measurable (X e)) → (∀ e, ∫ ω, X e ω ∂μ = 0) → (∀ e ω, X e ω ∈ Set.Icc (-1 : ℝ) 1) →
    μ.real {ω | ∃ u : Fin n → ℝ, K ^ 2 * (max n p : ℕ) * ∑ i, u i ^ 2 <
        ∑ j, (∑ i, u i * X (i, j) ω) ^ 2} ≤
      ((n : ℝ) + p) ^ (-1 : ℝ) + ((n : ℝ) * p) ^ (-1 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_measureReal_quad_gt_le (NNReal.sqrt ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2)) 0 one_pos
  refine ⟨K, hK0, fun n p Ω _ μ _ X hind hmeas hcent hbd =>
    hK n p Ω μ X hind hmeas hcent fun e => ?_⟩
  exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas e).aemeasurable
    (ae_of_all _ (hbd e)) (hcent e)).hasSubexponentialMGF 0

end MathlibExtTest.Probability.RandomMatrix.SubexponentialEntries
