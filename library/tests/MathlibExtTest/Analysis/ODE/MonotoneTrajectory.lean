/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.MonotoneTrajectory
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

/-! # Changing variables along a trajectory with time coordinate `2t` -/

open Set MathlibExt.Analysis.ODE

example :
    let S := Icc (0 : ℝ) 1
    let f := fun t : ℝ ↦ 2 * t
    let T := Function.invFunOn f S
    HasDerivWithinAt T (1 / 2) (f '' S) 2 ∧
      HasDerivWithinAt ((fun t : ℝ ↦ t ^ 2) ∘ T) 1 (f '' S) 2 := by
  have hv : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul 2
  have hw : HasDerivAt (fun t : ℝ ↦ t ^ 2) 2 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ))
  have h := hasDerivWithinAt_reparametrize (S := Icc (0 : ℝ) 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
    (continuous_const.mul continuous_id).continuousOn
    (fun _ _ _ _ h ↦ mul_lt_mul_of_pos_left h (by norm_num : (0 : ℝ) < 2))
    hv.hasDerivWithinAt hw.hasDerivWithinAt (by norm_num)
  norm_num at h ⊢
  exact h

-- A zero majorant forces the entire limiting displacement to vanish.
example {u : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn u (Ici c))
    (hd : ∀ x, c < x → HasDerivAt u 0 x) : Filter.Tendsto u Filter.atTop (nhds (u c)) := by
  obtain ⟨L, hl, hlo, hup⟩ := exists_tendsto_of_deriv_le_integrable (d := fun _ ↦ 0)
    (k := fun _ ↦ 0) hc hd (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (by simp)
  have hle : L ≤ u c := by simpa only [MeasureTheory.integral_zero, add_zero] using hup
  rwa [hle.antisymm hlo] at hl
