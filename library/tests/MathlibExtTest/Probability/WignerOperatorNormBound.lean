/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WignerOperatorNormBound

/-!
# The strong Bai–Yin upper bound

`wigner_opNorm_le_two_add` with `ε = 1`, and the limit superior form it implies.
-/

namespace MathlibExtTest.Probability.WignerOperatorNormBound

open MeasureTheory ProbabilityTheory Filter Real
open MathlibExt.Probability.WignerOperatorNormWanted
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem

-- With `ε = 1`: almost surely, `‖M_n‖ ≤ 3√n` for all large `n`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hiid : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    (hint : ∀ i j, i ≤ j → Integrable (X i j) μ)
    (hsq : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 2) μ)
    (h4 : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 4) μ)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix X n ω)‖ ≤ 3 * √n := by
  filter_upwards [wigner_opNorm_le_two_add μ X hmeas hindep hiid hint hsq h4 hmean hvar]
    with ω hω
  filter_upwards [hω 1 one_pos] with n hn
  linarith

-- The limit superior form: almost surely, `limsup ‖M_n‖ / √n ≤ 2`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    (hiid : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (X i j) (X i' j') μ μ)
    (hint : ∀ i j, i ≤ j → Integrable (X i j) μ)
    (hsq : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 2) μ)
    (h4 : ∀ i j, i ≤ j → Integrable (fun ω => X i j ω ^ 4) μ)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0)
    (hvar : ∀ i j, i ≤ j → ∫ ω, X i j ω ^ 2 ∂μ = 1) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ =>
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (wignerMatrix X n ω)‖ / √n) atTop ≤ 2 := by
  filter_upwards [wigner_opNorm_le_two_add μ X hmeas hindep hiid hint hsq h4 hmean hvar]
    with ω hω
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => by positivity) ?_
  filter_upwards [hω ε hε, eventually_ge_atTop 1] with n hn hn1
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hn1))]
  exact hn

end MathlibExtTest.Probability.WignerOperatorNormBound
