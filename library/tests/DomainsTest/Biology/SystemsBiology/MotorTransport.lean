/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.MotorTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit bounded force–velocity curve and the two noise regimes -/

open MotorTransport Real Set

noncomputable section
namespace MotorTransportTest

private def curve (x : ℝ) := 1 / 2 - (2 / π) * arctan (2 * x - 1)
private def slope (x : ℝ) := -(4 / π) * (1 + (2 * x - 1) ^ 2)⁻¹

private theorem curve_deriv (x : ℝ) : HasDerivAt curve (slope x) x := by
  have h := (((hasDerivAt_id' x).const_mul 2).sub_const 1).arctan
  convert (h.const_mul (2 / π)).const_sub (1 / 2 : ℝ) using 1
  · rfl
  unfold slope
  ring

private theorem curvature (x : ℝ) :
    deriv^[2] curve x = (16 / π) * (2 * x - 1) / (1 + (2 * x - 1) ^ 2) ^ 2 := by
  have h := ((((hasDerivAt_id' x).const_mul 2).sub_const 1).pow 2).const_add 1
  have hn : 1 + (2 * x - 1) ^ 2 ≠ 0 := by positivity
  change deriv (deriv curve) x = _
  rw [show deriv curve = slope from funext fun t => (curve_deriv t).deriv]
  have hd := (h.inv hn).const_mul (-(4 / π))
  refine hd.deriv.trans ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  ring

private theorem valid : Admissible curve := by
  have hc : Continuous curve := continuous_iff_continuousAt.mpr fun x =>
    (curve_deriv x).continuousAt
  have hπ := Real.pi_pos
  refine ⟨hc, strictAnti_of_hasDerivAt_neg curve_deriv ?_, ⟨2, ?_⟩, ?_, ?_,
    ⟨1 / 4, by norm_num, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    exact mul_neg_of_neg_of_pos (by exact neg_lt_zero.mpr (by positivity)) (by positivity)
  · intro x
    rw [Real.norm_eq_abs, abs_le]
    unfold curve
    constructor <;> field_simp <;>
      linarith [arctan_lt_pi_div_two (2 * x - 1), neg_pi_div_two_lt_arctan (2 * x - 1)]
  · norm_num [curve, arctan_neg, arctan_one]; field_simp; ring
  · norm_num [curve, arctan_one]; field_simp; ring
  · intro x hx
    rw [curvature]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
      (by positivity)
  · intro x hx
    rw [curvature]
    exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (f' := fun x => slope x + slope (-x) * (-1)) (by fun_prop) ?_ ?_
    · intro x _
      exact ((curve_deriv x).add
        ((curve_deriv (-x)).comp x (hasDerivAt_id' x).neg)).hasDerivWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      unfold slope
      field_simp
      nlinarith
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (f' := fun x => slope (1 + x) * 1 + slope (1 - x) * (-1)) (by fun_prop) ?_ ?_
    · intro x _
      exact (((curve_deriv (1 + x)).comp x ((hasDerivAt_id' x).const_add 1)).add
        ((curve_deriv (1 - x)).comp x ((hasDerivAt_id' x).const_sub 1))).hasDerivWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      unfold slope
      field_simp
      nlinarith

example : speed curve (1 / 2) 1 0 < 1 ∧
    ∃ F, IsLeast {u | speed curve (1 / 2) 1 u ≤ 0} F ∧ 4 < F := by
  have h := two_identical_motors valid (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  obtain ⟨c, hc, hl⟩ := h.2.1
  constructor
  · simpa only [mul_zero, valid.2.2.2.1] using (hl 0 (by simpa using hc)).1
  · norm_num at h ⊢
    exact h.2.2.2.1

example : IsLeast {u | pairDrift curve (1 / 2) u 0 ≤ 0} 4 := by
  convert (no_noise valid (by norm_num : (0 : ℝ) < 1 / 2)).2.2.2 using 1
  norm_num

-- The leading motor is slower. Replacing the two signed shifts by the same one loses this.
example {x y : ℝ} (hxy : y < x) :
    cargoDrift curve 1 x ((x + y) / 2) (1 / 4) < cargoDrift curve 1 y ((x + y) / 2) (1 / 4) := by
  obtain ⟨_, _, _, _, _, _, hd, hm, _⟩ := two_identical_motors valid zero_lt_one zero_lt_one
  rw [(hd x y).1, (hd x y).2]
  exact hm (by linarith)

end MotorTransportTest
