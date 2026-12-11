/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.LienardFirstArc
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-! # First-arc curvature tests -/

@[expose] public section

open LienardFirstArc Set

-- The upper semicircle launches at height 5, turns at abscissa 5, and has speed 4 at 3.
example :
    let q (u : ℝ) := Real.sqrt (25 - u ^ 2)
    IsFirstArc (fun _ => 0) q 5 ∧ q 0 = 5 ∧ deriv (deriv q) 3 = -25 / 64 := by
  intro q
  have rad_pos {u : ℝ} (hu : u ∈ Ico 0 5) : 0 < 25 - u ^ 2 := by
    have h := mul_pos (sub_pos.mpr hu.2) (show 0 < 5 + u by linarith [hu.1])
    nlinarith
  have arc : IsFirstArc (fun _ => 0) q 5 := by
    refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
    · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn
    · intro u hu
      simpa only [add_zero] using Real.sqrt_pos.2 (rad_pos hu)
    · norm_num [q]
    · intro u hu
      have hd : HasDerivAt (fun x : ℝ => 25 - x ^ 2) (-(2 * u)) u := by
        simpa using ((hasDerivAt_id u).pow 2).const_sub (25 : ℝ)
      apply (hd.sqrt (rad_pos hu).ne').hasDerivWithinAt.congr_deriv
      dsimp [q]
      field_simp [(Real.sqrt_pos.2 (rad_pos hu)).ne']
      ring
  refine ⟨arc, by norm_num [q], ?_⟩
  rw [arc.secondDeriv (differentiableAt_const _) (show (3 : ℝ) ∈ Ioo 0 5 by constructor <;> norm_num)]
  norm_num [q]
