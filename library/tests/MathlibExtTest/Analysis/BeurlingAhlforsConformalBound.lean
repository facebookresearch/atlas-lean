/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BeurlingAhlforsConformalBound

/-! Tests for `MathlibExt.Analysis.BeurlingAhlforsConformalBound`. -/

set_option autoImplicit false

namespace MathlibExtTest.BeurlingAhlforsConformalBound

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsConformalBound

/-- At `p = 2` the bound is `√(2 · 2 · 1) = 2`. -/
example : IsBound 2 (Real.sqrt (2 * 2 * (2 - 1))) := isBound_sqrt_two_mul_mul_sub_one le_rfl

/-- At `p = 3` the bound is `√12`. -/
example : beurlingNorm 3 ≤ Real.sqrt 12 := by
  have h := beurlingNorm_le_sqrt_two_mul_mul_sub_one (p := 3) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The phase constant: `√(2(p-1)/p) · √(2p(p-1)) = 2(p-1)` (at `p = 4`). -/
example : Real.sqrt (2 * (4 - 1) / 4) * Real.sqrt (2 * 4 * (4 - 1)) = 2 * (4 - 1) :=
  sqrt_mul_sqrt_eq (by norm_num)

/-- The duality test function at `p = 2` is the identity. -/
example (w : ℂ) : dualPow 2 w = w := by simp [dualPow]

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.integrable_fourier_of_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.integrable_fourier_of_smooth

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.integrable_norm_rpow_of_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.integrable_norm_rpow_of_smooth

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.integrable_norm_sq_of_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.integrable_norm_sq_of_smooth

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.exists_radius_of_hasCompactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.exists_radius_of_hasCompactSupport

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.re_kappa_half_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.re_kappa_half_pairing_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.sqrt_mul_sqrt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.sqrt_mul_sqrt_eq

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.norm_integral_conj_div_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.norm_integral_conj_div_pairing_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.norm_integral_beurlingTransform_mul_conj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.norm_integral_beurlingTransform_mul_conj_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.continuous_dualPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.continuous_dualPow

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.rpow_mul_rpow_eq_rpow_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.rpow_mul_rpow_eq_rpow_add

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.mul_conj_dualPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.mul_conj_dualPow

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.norm_dualPow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.norm_dualPow

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.eLpNorm_le_of_forall_norm_integral_mul_conj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.eLpNorm_le_of_forall_norm_integral_mul_conj_le

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.eLpNorm_eq_ofReal_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.eLpNorm_eq_ofReal_integral

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.eLpNorm_beurlingTransform_le_sqrt_of_smooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.eLpNorm_beurlingTransform_le_sqrt_of_smooth

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.isBound_sqrt_two_mul_mul_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.isBound_sqrt_two_mul_mul_sub_one

/--
info: 'MathlibExt.Analysis.BeurlingAhlforsConformalBound.beurlingNorm_le_sqrt_two_mul_mul_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.BeurlingAhlforsConformalBound.beurlingNorm_le_sqrt_two_mul_mul_sub_one

end MathlibExtTest.BeurlingAhlforsConformalBound
