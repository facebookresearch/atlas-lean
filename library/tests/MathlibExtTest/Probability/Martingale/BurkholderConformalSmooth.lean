/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalSmooth

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalSmooth`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalSmooth

open MathlibExt.Probability.Martingale.BurkholderConformal

/-- The smoothed conformal step at `p = 3`, extremal `|κ|² = 4/3`, at the origin (where `U` has
its kinks and `U_η` has none). -/
example (η : ℝ) (hη : η ≠ 0) (α β δ κ : ℂ) (hκ : ‖κ‖ ^ 2 = 4 / 3) :
    ∑ j, hessFormη 3 η 0 0 (stepH α β δ j) (stepK κ α j) ≤ 0 :=
  sum_hessFormη_step_nonpos (by norm_num) hη 0 0 α β δ κ (by rw [hκ]; norm_num)

/-- `hessFormη` is the second derivative of `U_η` along any line, at any time. -/
example {p η : ℝ} (hη : η ≠ 0) (x y H K : ℂ) (t : ℝ) :
    HasDerivAt (deriv fun t : ℝ => smoothU p η (x + t * H) (y + t * K))
      (hessFormη p η (x + t * H) (y + t * K) H K) t :=
  hasDerivAt_deriv_smoothU_line hη x y H K t

/-- At `σ = 0` the smoothed form is the unsmoothed one. -/
example (p a b X Y m s : ℝ) : smoothForm p a b X Y m s 0 = conformalForm p a b X Y m s := by
  simp [smoothForm]

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.bjΦb_div_sub_bjΦbb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.bjΦb_div_sub_bjΦbb

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.add_two_mul_add_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.add_two_mul_add_ge

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.smoothForm_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.smoothForm_nonpos

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.smoothNorm_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.smoothNorm_pos

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.re_mul_conj_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.re_mul_conj_sq_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.radη_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.radη_sq_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.re_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.re_sq_eq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_radη_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_radη_sq_eq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessFormη_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessFormη_eq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessFormη_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessFormη_nonpos

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessFormη_step_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessFormη_step_nonpos

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.re_mul_conj_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.re_mul_conj_line

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.smoothNorm_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.smoothNorm_line

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_smoothNorm_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_smoothNorm_line

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_radη_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_radη_line

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_smoothU_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_smoothU_line

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_lineUη1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_lineUη1

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_deriv_smoothU_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_deriv_smoothU_line

end MathlibExtTest.BurkholderConformalSmooth
