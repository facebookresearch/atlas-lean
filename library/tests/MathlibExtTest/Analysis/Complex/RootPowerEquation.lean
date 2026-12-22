/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.Complex.RootPowerEquation

/-!
# Tests for the root field on the state disc

* On the state disc `|w| < δ`, for `δ > 0`, the base `(1 + w/δ)/2` has positive real part, and
  the field is `M exp(Log((1 + w/δ)/2)/m)`, with the principal logarithm.
* The field at `0` is `M (1/2)^{1/m}`; for `m = 1` it is the affine map `M (1 + w/δ)/2`.
* For `m = 1` and `δ ≠ 0`, `z ↦ δ (exp(M z/(2δ)) - 1)` solves the initial value problem on the set
  of points where its values lie in the state disc.
-/

namespace MathlibExtTest.Analysis.Complex.RootPowerEquation

open _root_.Complex Metric

/- On the state disc, the base of the power has positive real part. -/
theorem re_base_pos {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) δ) :
    0 < ((1 + w / δ) / 2).re := by
  have hw' : ‖w‖ < δ := by simpa using hw
  have hre : -δ < w.re := by linarith [neg_abs_le w.re, abs_re_le_norm w]
  have h : (w / (δ : ℂ)).re = w.re / δ := by simp [div_ofReal_re]
  have hq : -1 < w.re / δ := by rw [lt_div_iff₀ hδ]; linarith
  simp only [div_ofNat_re, add_re, one_re, h]
  linarith

/- On the state disc, the field is `M exp(Log((1 + w/δ)/2)/m)`. -/
theorem rootPowerField_eq_exp {M δ m : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) δ) :
    rootPowerField M δ m w = M * exp (log ((1 + w / δ) / 2) / m) := by
  have hne : (1 + w / δ) / 2 ≠ 0 := fun h => by
    have := re_base_pos hδ hw
    rw [h, zero_re] at this
    exact lt_irrefl _ this
  rw [rootPowerField, cpow_def_of_ne_zero hne, mul_one_div]

theorem rootPowerField_zero (M δ m : ℝ) :
    rootPowerField M δ m 0 = M * (1 / 2) ^ ((1 : ℂ) / m) := by
  simp [rootPowerField]

theorem rootPowerField_one (M δ : ℝ) (w : ℂ) :
    rootPowerField M δ 1 w = M * ((1 + w / δ) / 2) := by
  simp [rootPowerField]

/- For `m = 1`, the field is affine and `z ↦ δ (exp(M z/(2δ)) - 1)` solves the initial value
problem wherever its values lie in the state disc. -/
example (M δ : ℝ) (hδ : δ ≠ 0) :
    IsRootPowerSolution M δ 1 {z | (δ : ℂ) * (exp (M * z / (2 * δ)) - 1) ∈ ball (0 : ℂ) δ}
      (fun z => δ * (exp (M * z / (2 * δ)) - 1)) := by
  refine ⟨by simp, fun z hz => ⟨hz, ?_⟩⟩
  have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ
  rw [rootPowerField_one]
  have h := (((hasDerivAt_id z).const_mul ((M : ℂ) / (2 * δ))).cexp.sub_const 1).const_mul (δ : ℂ)
  convert h using 1
  · funext x
    simp only [id]
    ring_nf
  · simp only [id]
    field_simp
    ring_nf

end MathlibExtTest.Analysis.Complex.RootPowerEquation
