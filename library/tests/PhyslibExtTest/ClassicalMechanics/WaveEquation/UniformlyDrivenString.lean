/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.WaveEquation.UniformlyDrivenString
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open PhyslibExt.ClassicalMechanics.WaveEquation Real Set

-- The drive has unit amplitude. The profile vanishes at both ends but not at the midpoint.
example : IsCosineResponse (2 * π) 1 1 1 (fun x => cos x - 1) ∧
    ¬ IsDrivenStringFromRest (2 * π) 1 1 1 (fun x t => (cos x - 1) * cos (1 * t)) := by
  constructor
  · refine ⟨by positivity, one_pos, one_pos, ?_, ?_, ?_, ?_⟩
    · fun_prop
    · fun_prop
    · intro t _; simp
    · intro x _ t _
      simp only [one_mul]
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field,
        iteratedDeriv_fun_sub (by fun_prop) (by fun_prop)]
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_cos', deriv.fun_neg,
        Real.deriv_sin, deriv_const']
      ring
  · intro h
    have e := (h.2 π ⟨pi_pos.le, by linarith [pi_pos]⟩).1
    norm_num at e

-- No positivity condition is imposed on the drive amplitude.
example : IsDrivenStringFromRest 1 1 1 0 (fun _ _ => 0) := by
  refine ⟨⟨one_pos, one_pos, one_pos, ?_, ?_, by simp, ?_⟩, ?_⟩
  · exact continuousOn_const
  · exact contDiffOn_const
  · intros; simp
  · exact fun _ _ => ⟨rfl, (hasDerivAt_const _ _).hasDerivWithinAt⟩
