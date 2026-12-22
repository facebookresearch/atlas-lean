/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BeurlingAhlforsMartingaleBound

/-! Tests for `MathlibExt.Analysis.BeurlingAhlforsMartingaleBound`. -/

set_option autoImplicit false

namespace MathlibExtTest.BeurlingAhlforsMartingaleBound

open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsMartingaleBound

/-- Concrete instantiation at `p = 2` (`4 (p* - 1) = 4`). -/
example : IsBound 2 4 := by
  have h := isBound_four_mul_pstar_sub_one (p := 2) (by norm_num)
  have hp : 4 * (pstar 2 - 1) = 4 := by rw [pstar_two]; norm_num
  rwa [hp] at h

/-- Concrete norm bound at `p = 2`: `‖B‖₂ ≤ 4`. -/
example : beurlingNorm 2 ≤ 4 := by
  have h := beurlingNorm_le_four_mul_pstar_sub_one (p := 2) (by norm_num)
  have hp : 4 * (pstar 2 - 1) = 4 := by rw [pstar_two]; norm_num
  rwa [hp] at h

/-- Concrete instantiation at `p = 3` (`p* = 3`, `4 (p* - 1) = 8`). -/
example : IsBound 3 8 := by
  have h := isBound_four_mul_pstar_sub_one (p := 3) (by norm_num)
  have hp : 4 * (pstar 3 - 1) = 8 := by unfold pstar; norm_num
  rwa [hp] at h

/-- Concrete norm bound at `p = 3`: `‖B‖₃ ≤ 8`. -/
example : beurlingNorm 3 ≤ 8 := by
  have h := beurlingNorm_le_four_mul_pstar_sub_one (p := 3) (by norm_num)
  have hp : 4 * (pstar 3 - 1) = 8 := by unfold pstar; norm_num
  rwa [hp] at h

/-- Concrete instantiation at `p = 4` (`p* = 4`, `4 (p* - 1) = 12`). -/
example : IsBound 4 12 := by
  have h := isBound_four_mul_pstar_sub_one (p := 4) (by norm_num)
  have hp : 4 * (pstar 4 - 1) = 12 := by unfold pstar; norm_num
  rwa [hp] at h

/-- Concrete norm bound at `p = 4`: `‖B‖₄ ≤ 12`. -/
example : beurlingNorm 4 ≤ 12 := by
  have h := beurlingNorm_le_four_mul_pstar_sub_one (p := 4) (by norm_num)
  have hp : 4 * (pstar 4 - 1) = 12 := by unfold pstar; norm_num
  rwa [hp] at h

/-- Concrete dual-exponent instantiation at `p = 3 / 2` (`p* = 3`, `4 (p* - 1) = 8`). -/
example : beurlingNorm (3 / 2) ≤ 8 := by
  have h := beurlingNorm_le_four_mul_pstar_sub_one (p := 3 / 2) (by norm_num)
  have hp : 4 * (pstar (3 / 2) - 1) = 8 := by unfold pstar; norm_num
  rwa [hp] at h

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.isBound_four_mul_pstar_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.isBound_four_mul_pstar_sub_one

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.beurlingNorm_le_four_mul_pstar_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.beurlingNorm_le_four_mul_pstar_sub_one

/-- The generic transfer: a bound on `C_c^∞(ℂ, ℂ)` gives an admissible `L^p` bound. -/
example {C : ℝ} (hC : 0 < C)
    (hsm : ∀ f : ℂ → ℂ, HasCompactSupport f → ContDiff ℝ (⊤ : ℕ∞) f →
      MeasureTheory.eLpNorm (beurlingTransform f) (ENNReal.ofReal 3) MeasureTheory.volume ≤
        ENNReal.ofReal C * MeasureTheory.eLpNorm f (ENNReal.ofReal 3) MeasureTheory.volume) :
    IsBound 3 C :=
  isBound_of_smooth_bound (by norm_num) hC hsm

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.isBound_of_smooth_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.isBound_of_smooth_bound

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.beurlingTransform_eq_fourierInv_conj_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.beurlingTransform_eq_fourierInv_conj_div

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.integral_beurlingTransform_mul_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.integral_beurlingTransform_mul_conj

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.continuous_beurlingTransform_of_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.continuous_beurlingTransform_of_smooth

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.beurlingTransform_add_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.beurlingTransform_add_ae

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.beurlingTransform_smul_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.beurlingTransform_smul_ae

end MathlibExtTest.BeurlingAhlforsMartingaleBound
