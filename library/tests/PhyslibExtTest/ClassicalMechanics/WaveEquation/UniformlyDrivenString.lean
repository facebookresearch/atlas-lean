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

/-!
# Checks for the uniformly driven string

Distinguish the cosine response from the solution starting from rest.

## i. Overview

Check both initial conditions separately and allow arbitrary corner values.

## ii. Key results

The examples exercise the predicates without adding new API.

## iii. Table of contents

- A. Cosine response and rest data

## iv. References

- `PhyslibExt.ClassicalMechanics.WaveEquation.UniformlyDrivenString`
-/

open PhyslibExt.ClassicalMechanics.WaveEquation Real Set

/-! ## A. Cosine response and rest data -/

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
    have e := (h.2 π ⟨pi_pos, by linarith [pi_pos]⟩).1
    norm_num at e

-- No positivity condition is imposed on the drive amplitude.
example : IsDrivenStringFromRest 1 1 1 0 (fun _ _ => 0) := by
  refine ⟨⟨one_pos, one_pos, one_pos, ?_, ?_, by simp, ?_⟩, ?_⟩
  · exact continuousOn_const
  · exact contDiffOn_const
  · intros; simp
  · exact fun _ _ => ⟨rfl, (hasDerivAt_const _ _).hasDerivWithinAt⟩

-- Zero displacement is not enough: the midpoint has unit velocity.
example : IsUniformlyDrivenString π 1 1 0 (fun x t => sin x * sin t) ∧
    (∀ x ∈ Ioo 0 π, sin x * sin 0 = 0) ∧
    ¬ IsDrivenStringFromRest π 1 1 0 (fun x t => sin x * sin t) := by
  refine ⟨⟨pi_pos, one_pos, one_pos, ?_, ?_, ?_, ?_⟩, by simp, ?_⟩
  · fun_prop
  · fun_prop
  · intro t _; simp
  · intro x _ t _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Real.deriv_sin, Real.deriv_cos]
    ring
  · intro h
    have hv := (h.2 (π / 2) ⟨by positivity, by linarith [pi_pos]⟩).2
    have hd := ((Real.hasDerivAt_sin 0).const_mul (sin (π / 2))).hasDerivWithinAt (s := Ici 0)
    have hu := uniqueDiffWithinAt_Ici (0 : ℝ)
    have e := (hd.derivWithin hu).symm.trans (hv.derivWithin hu)
    simp at e

-- The positive-time strip excludes (0,0); prescribed data do not constrain that corner.
example : IsDrivenStringFromRest 1 1 1 0
    (fun x t => if x = 0 ∧ t = 0 then 1 else 0) := by
  refine ⟨⟨one_pos, one_pos, one_pos, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (continuousOn_const (c := (0 : ℝ))).congr (fun p hp => by simp [ne_of_gt hp.2])
  · exact (contDiffOn_const (c := (0 : ℝ))).congr (fun p hp => by simp [ne_of_gt hp.2])
  · intro t ht; simp [ht.ne']
  · intro x hx t ht; simp [hx.1.ne', ht.ne']
  · intro x hx
    simp only [hx.1.ne', false_and, ite_false]
    exact ⟨trivial, (hasDerivAt_const _ _).hasDerivWithinAt⟩
