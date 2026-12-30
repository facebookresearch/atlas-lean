/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn

/-!
# Tests for the Berger–Coburn preliminaries on the Fock space

* `k_0` is a unit vector, and the overlap of `k_0` and `k_2` has modulus `e^{-1}`.
* A plane wave with `ξ = 0` has heat transform `1`; a plane wave is a bounded symbol, so its
  Toeplitz form is bounded, and so is that of every translate.
* The constant symbol `1` is admissible, and Looi's bound applies to it.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.InnerProductSpace.FockBergerCoburnTests

open MeasureTheory Complex
open MathlibExt.Analysis.BergerCoburnHeatFlowWanted
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn

example : l2Norm (coherent 0) = 1 := l2Norm_coherent 0

example :
    ‖∫ z, coherent 0 z * (starRingEnd ℂ) (coherent 2 z) ∂fockMeasure‖ = Real.exp (-1) := by
  rw [norm_integral_coherent_mul_conj]
  norm_num

example (z : ℂ) : heatTransform (fun w => exp (I * (inner ℝ (0 : ℂ) w : ℝ))) z = 1 := by
  rw [heatTransform_planeWave]
  simp

/-- A plane wave has modulus one. -/
theorem norm_planeWave_le (ξ w : ℂ) : ‖exp (I * (inner ℝ ξ w : ℝ))‖ ≤ 1 := by
  rw [norm_exp]
  simp

example (ξ : ℂ) : ToeplitzBounded fun w => exp (I * (inner ℝ ξ w : ℝ)) :=
  toeplitzBounded_of_norm_le _ 1 (norm_planeWave_le ξ)

example (ξ a : ℂ) : ToeplitzBounded fun w => exp (I * (inner ℝ ξ (w - a) : ℝ)) :=
  ToeplitzBounded.comp_sub (toeplitzBounded_of_norm_le _ 1 (norm_planeWave_le ξ)) a

example (ξ : ℂ) : ∃ M : ℝ, ∀ z, ‖heatTransform (fun w => exp (I * (inner ℝ ξ w : ℝ))) z‖ ≤ M :=
  (bounded_symbol_baseline _ 1 (norm_planeWave_le ξ)).2

example (a : ℂ) : ‖heatTransform (fun _ => (1 : ℂ)) a‖ ≤ 2 * l2Norm (fun z => 1 * coherent a z) :=
  norm_heatTransform_le _ measurable_const a
    (integrable_norm_mul_coherent_sq_of_norm_le _ measurable_const 1 (fun _ => by simp) a)

#print axioms integral_fockMeasure
#print axioms l2Norm_coherent
#print axioms memLp_combo
#print axioms integral_coherent_mul_conj
#print axioms norm_integral_coherent_mul_conj
#print axioms norm_heatTransform_le_two_div_sqrt_three
#print axioms norm_heatTransform_le
#print axioms heatTransform_planeWave
#print axioms heatTransform_comp_sub
#print axioms heatTransform_bounded_comp_sub_iff
#print axioms weyl_coherent
#print axioms weyl_combo
#print axioms l2Norm_weyl
#print axioms integral_comp_sub_eq_weyl
#print axioms ToeplitzBounded.comp_sub
#print axioms toeplitzBounded_comp_sub_iff
#print axioms toeplitzBounded_of_norm_le
#print axioms norm_heatTransform_le_of_norm_le
#print axioms bounded_symbol_baseline
#print axioms integrable_norm_mul_coherent_sq_of_norm_le

end MathlibExtTest.Analysis.InnerProductSpace.FockBergerCoburnTests
