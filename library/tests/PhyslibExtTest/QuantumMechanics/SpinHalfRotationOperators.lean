/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumMechanics.SpinHalfRotationOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `PhyslibExt.QuantumMechanics.SpinHalfRotationOperators`

Positive tests on concrete spin-1/2 rotations (`U ![0, 1, 0] π`, `U ![0, 1, 0] (2 * π) = -1`,
`U ![0, 1, 0] (4 * π) = 1`, and passive `y`-flip on `![2, 3]`), plus a genuine negative
boundary test showing that dropping unit-axis normalization (`n = ![0, 0, 0]`) breaks
`U n (2 * π) = -1`.
-/

namespace PhyslibExtTest.QuantumMechanics.SpinHalfRotationOperators

open Matrix Complex
open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen
open WantedExt.Physics

/-- Positive test: spin-1/2 `y`-rotation at `π`, `2π`, `4π` and passive `y`-flip on `![2, 3]`. -/
example :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![spinHalfJx 2, spinHalfJy 2, spinHalfJz 2]
    let nσ : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun a =>
      (a 0 : ℂ) • σ 0 + (a 1 : ℂ) • σ 1 + (a 2 : ℂ) • σ 2
    let U : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun a θ =>
      NormedSpace.exp ((-I * (θ : ℂ) / 2) • nσ a)
    U ![0, 1, 0] Real.pi = !![(0 : ℂ), -1; 1, 0] ∧
      U ![0, 1, 0] (2 * Real.pi) = -1 ∧
      U ![0, 1, 0] (4 * Real.pi) = 1 ∧
      U ![0, 1, 0] (-Real.pi) *ᵥ ![2, 3] = ![3, -2] := by
  intro σ nσ U
  have h := spinHalf_rotation_operators ![0, 1, 0] (by norm_num)
  refine ⟨?_, h.2.2.2.2.1, (h.2.2.2.2.2.1 (4 * Real.pi)).mpr ⟨1, by ring⟩,
    h.2.2.2.2.2.2.2.2 ![2, 3]⟩
  have hy : U ![0, 1, 0] Real.pi =
      !![(Real.cos (Real.pi / 2) : ℂ), -(Real.sin (Real.pi / 2) : ℂ);
        (Real.sin (Real.pi / 2) : ℂ), (Real.cos (Real.pi / 2) : ℂ)] :=
    (h.2.2.2.2.2.2.1 Real.pi).2.1
  rw [hy]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Genuine negative boundary test: dropping `hUnit` with the zero axis `n = ![0, 0, 0]`
gives `U ![0, 0, 0] (2 * π) = 1 ≠ -1`. -/
example :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![spinHalfJx 2, spinHalfJy 2, spinHalfJz 2]
    let nσ : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun a =>
      (a 0 : ℂ) • σ 0 + (a 1 : ℂ) • σ 1 + (a 2 : ℂ) • σ 2
    let U : (Fin 3 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun a θ =>
      NormedSpace.exp ((-I * (θ : ℂ) / 2) • nσ a)
    U ![0, 0, 0] (2 * Real.pi) ≠ -1 := by
  intro σ nσ U h
  have hzero : nσ ![0, 0, 0] = 0 := by simp [nσ]
  have h1 : U ![0, 0, 0] (2 * Real.pi) = 1 := by
    simp [U, hzero]
  rw [h1] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num at h00

end PhyslibExtTest.QuantumMechanics.SpinHalfRotationOperators
