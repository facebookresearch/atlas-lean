/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WignerOperatorNormTendstoWignerOpNormDivSqrt

/-!
# Consequences of the Bai–Yin limit

The normalized norm eventually lies between one and three, and its square converges to four.
-/

namespace MathlibExtTest.Probability.WignerOperatorNormTendstoWignerOpNormDivSqrt

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
open MathlibExt.Probability.WignerOperatorNormWanted
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem (wignerMatrix)

section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
  (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
  (hiid : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
  (hint : ∀ i j, i ≤ j → Integrable (X i j) μ)
  (hsq : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 2) μ)
  (h4 : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 4) μ)
  (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
  (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1)

example : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
    1 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (wignerMatrix X n ω)‖ / √n ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (wignerMatrix X n ω)‖ / √n < 3 := by
  filter_upwards [tendsto_wigner_opNorm_div_sqrt μ X hmeas hindep hiid hint hsq h4 hmean hvar]
    with ω hω
  exact ((tendsto_order.mp hω).1 1 (by norm_num)).and
    ((tendsto_order.mp hω).2 3 (by norm_num))

example : ∀ᵐ ω ∂μ, Tendsto
    (fun n : ℕ => (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (wignerMatrix X n ω)‖ / √n) ^ 2)
    atTop (𝓝 4) := by
  filter_upwards [tendsto_wigner_opNorm_div_sqrt μ X hmeas hindep hiid hint hsq h4 hmean hvar]
    with ω hω
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hω.pow 2

end

end MathlibExtTest.Probability.WignerOperatorNormTendstoWignerOpNormDivSqrt
