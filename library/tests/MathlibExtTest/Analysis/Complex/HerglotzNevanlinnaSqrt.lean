/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.HerglotzNevanlinnaSqrt

/-!
# Tests for the principal square root of a holomorphic self-map of the upper half-plane

The identity map of the upper half-plane, the value at `I`, and the square of `exp (log w / 2)`.
-/

open Complex
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open MathlibExt.Analysis.Complex

/-- The identity is a holomorphic self-map of the upper half-plane. -/
private theorem isHerglotzNevanlinna_id : IsHerglotzNevanlinna id :=
  ⟨differentiableOn_id, fun _ hz => hz⟩

-- For `F = id`, the principal square root `z ↦ exp (log z / 2)` and `I` times it are holomorphic
-- self-maps of the upper half-plane.
example : IsHerglotzNevanlinna (fun z => exp (log z / 2)) ∧
    IsHerglotzNevanlinna (fun z => I * exp (log z / 2)) :=
  let h := isHerglotzNevanlinna_exp_log_div_two isHerglotzNevanlinna_id
  ⟨h.1, h.2.1⟩

-- At `I` the principal square root is `exp (π I / 4)`, with real part `√2 / 2 > 0`.
example : (exp (log I / 2)).re = Real.sqrt 2 / 2 := by
  rw [log_I, exp_re]
  have him : (↑Real.pi / 2 * I / 2).im = Real.pi / 4 := by
    simp only [div_ofNat_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, div_ofNat_re]
    ring
  have hre : (↑Real.pi / 2 * I / 2).re = 0 := by
    simp [div_ofNat_re, mul_re]
  rw [him, hre, Real.exp_zero, one_mul, Real.cos_pi_div_four]

example : 0 < (exp (log I / 2)).re ∧ 0 < (exp (log I / 2)).im :=
  re_pos_and_im_pos_exp_log_div_two (by simp)

-- `exp (log w / 2)` is a square root of `w ≠ 0`.
example {w : ℂ} (hw : w ≠ 0) : exp (log w / 2) ^ 2 = w := by
  rw [← exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, exp_log hw]
