/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.OscillationAtInfinity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Tests for oscillation at the infinite endpoint -/

open Set Real MathlibExt.Analysis.ODE

namespace MathlibExtTest.Analysis.ODE.OscillationAtInfinity

-- With `q = -1` the equation is `u'' = -u`, and the sine is a nonzero solution with zeros at
-- every multiple of `π`, so the equation is oscillatory at `+∞`.
example : IsOscillatoryAtTop (fun _ ↦ -1) := by
  refine ⟨sin, contDiff_sin.contDiffOn, fun x _ ↦ ?_, ⟨π / 2, mem_Ioi.2 (by positivity), by simp⟩,
    fun R _ ↦ ?_⟩
  · rw [Real.deriv_sin, Real.deriv_cos]
    ring
  · refine ⟨(⌈R / π⌉₊ + 1 : ℕ) * π, ?_, by exact_mod_cast sin_nat_mul_pi _⟩
    have h := Nat.le_ceil (R / π)
    rw [div_le_iff₀ pi_pos] at h
    push_cast
    nlinarith [pi_pos]

-- Only the values of the potential on `(0, ∞)` matter.
example (q q' : ℝ → ℝ) (h : EqOn q q' (Ioi 0)) :
    IsOscillatoryAtTop q ↔ IsOscillatoryAtTop q' := by
  constructor <;> rintro ⟨u, hu, hsol, hne, hz⟩ <;> refine ⟨u, hu, fun x hx ↦ ?_, hne, hz⟩
  · rw [← h hx]; exact hsol x hx
  · rw [h hx]; exact hsol x hx

-- The zero function solves every such equation but has no nonzero value on `(0, ∞)`, so it is
-- not a witness of oscillation.
example : ¬ ∃ x ∈ Ioi (0 : ℝ), (fun _ ↦ (0 : ℝ)) x ≠ 0 := by
  simp

end MathlibExtTest.Analysis.ODE.OscillationAtInfinity
