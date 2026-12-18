/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.DivergenceFreeFlow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # A constant field translates the plane without changing its area -/

open MeasureTheory

example (v : Fin 2 → ℝ) (t : ℝ) :
    MeasurePreserving (fun x ↦ x + t • v) volume volume := by
  apply ODE.measurePreserving_of_trace_fderiv_eq_zero (V := fun _ ↦ v) contDiff_const
    (φ := fun s x ↦ x + s • v) _ _ _ t _ volume
  · intro x; simp
  · intro x; simp
  · intro x s
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  · exact (Equiv.addRight (t • v)).bijective
