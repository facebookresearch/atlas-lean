/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.RayReturn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Checks for the return to the initial ray

* The rotations `t ↦ exp (± t i)` have angular speed `± 1`, so they come back to the ray through
  `1` within the time `2π`.
* The line `t ↦ 1 + t i` avoids `0` and has angular speed `1 / (1 + t²) > 0`, which is not bounded
  away from zero; it never comes back to the ray through `1` at a time `T > 0`. So the lower bound
  on the angular speed cannot be dropped.
-/

open Complex

namespace MathlibExtTest.Analysis.ODE.RayReturn

open MathlibExt.Analysis.ODE

-- The rotation `t ↦ exp (s t i)` for `s = 1` and `s = -1` has velocity `s i exp (s t i)`.
private lemma hasDerivAt_rotation (s t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (s * t * I)) (exp (s * t * I) * (s * I)) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul (s : ℂ)).mul_const I |>.cexp
  simpa only [id, mul_one, ofReal_one] using h

-- Rotations at angular speed `s = ± 1` come back to the ray through `1` within the time `2π`.
example (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 2 * Real.pi ∧
      ∃ r : ℝ, 0 < r ∧ exp (s * T * I) = r * exp (s * (0 : ℝ) * I) := by
  have hspeed : ∀ t : ℝ, 0 ≤ t →
      1 ≤ |((exp (s * t * I) * (s * I)) / exp (s * t * I)).im| := fun t _ => by
    rw [mul_div_cancel_left₀ _ (exp_ne_zero _)]
    rcases hs with rfl | rfl <;> norm_num
  have h := exists_pos_mul_eq_of_le_abs_im_div (q := fun t : ℝ => exp (s * t * I))
    (fun t _ => (hasDerivAt_rotation s t).hasDerivWithinAt) (by fun_prop) one_pos hspeed
  simpa only [div_one] using h

-- The angular speed of `t ↦ 1 + t i` is `1 / (1 + t²)`.
example (t : ℝ) : (I / (1 + t * I)).im = 1 / (1 + t ^ 2) := by
  rw [div_im]
  simp only [one_re, one_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    normSq_apply]
  rw [show (1 + (t * 0 - 0 * 1)) * (1 + (t * 0 - 0 * 1)) + (0 + (t * 1 + 0 * 0)) *
    (0 + (t * 1 + 0 * 0)) = 1 + t ^ 2 by ring]
  ring

-- The line `t ↦ 1 + t i` never comes back to the ray through `1`.
example : ¬ ∃ T : ℝ, 0 < T ∧ ∃ r : ℝ, 0 < r ∧ 1 + T * I = r * (1 + 0 * I) := by
  rintro ⟨T, hT, r, -, h⟩
  have := congrArg Complex.im h
  simp at this
  exact hT.ne' this

end MathlibExtTest.Analysis.ODE.RayReturn
