/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.HarmonicForcing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-!
# Examples of harmonic forcing
-/

open SecondOrderSystem

variable {n : ℕ}

-- A homogeneous system admits the stationary solution.
example (A : Matrix (Fin n) (Fin n) ℝ) {ω : ℝ} (hω : 0 < ω) :
    IsHarmonicallyForced A 0 ω 0 := by
  refine ⟨hω, fun i ↦ ⟨fun _ ↦ 0, fun t ↦ ⟨hasDerivAt_const t (0 : ℝ), ?_⟩⟩⟩
  simpa using hasDerivAt_const t (0 : ℝ)

-- With A = I and force amplitude -2 in each coordinate, xᵢ(t) = cos t solves the equation.
example : IsHarmonicallyForced (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ -2) 1
    (fun t _ ↦ Real.cos t) := by
  refine ⟨one_pos, fun i ↦ ⟨fun s ↦ -Real.sin s, fun t ↦ ⟨Real.hasDerivAt_cos t, ?_⟩⟩⟩
  have h : Real.cos t + -2 * Real.cos t = -Real.cos t := by ring
  simp only [Matrix.one_mulVec, one_mul, h]
  exact (Real.hasDerivAt_sin t).neg

-- The frequency condition also applies to the empty system.
example (A : Matrix (Fin 0) (Fin 0) ℝ) (F : Fin 0 → ℝ) (x : ℝ → Fin 0 → ℝ) :
    ¬ IsHarmonicallyForced A F 0 x :=
  fun h ↦ (lt_irrefl 0) h.1
