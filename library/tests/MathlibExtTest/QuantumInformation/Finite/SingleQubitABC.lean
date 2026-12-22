/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.QuantumInformation.Finite.SingleQubitABC
import Mathlib.Tactic.FinCases

/-! # Tests of the single-qubit ABC decomposition -/

open MathlibExt.QuantumInformation.SingleQubitEuler Matrix
open scoped Matrix Real

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

-- The central matrix -I must be recovered exactly, not just up to global phase.
example : ∃ A B C : Mat₂, A ∈ specialUnitaryGroup (Fin 2) ℂ ∧
    B ∈ specialUnitaryGroup (Fin 2) ℂ ∧ C ∈ specialUnitaryGroup (Fin 2) ℂ ∧
    A * B * C = 1 ∧ A * bitFlip * B * bitFlip * C = -1 := by
  refine (abc_decomposition (-1) ?_).1
  simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, Matrix.det_fin_two]

-- Unequal outer angles: the final z rotation is negative, and the result is iX, not -iX.
example :
    let A := rotationZ π * rotationY (π / 2)
    let B := rotationY (-(π / 2)) * rotationZ (-(π / 2))
    let C := rotationZ (-(π / 2))
    A * B * C = 1 ∧ A * bitFlip * B * bitFlip * C = Complex.I • bitFlip := by
  have hW : Complex.I • bitFlip ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [bitFlip, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [bitFlip, Matrix.det_fin_two]
  have he : Complex.I • bitFlip = rotationZ π * rotationY π * rotationZ 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bitFlip, rotationZ, rotationY, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.exp_pi_div_two_mul_I]
  obtain ⟨_, _, _, _, hI, _, hX⟩ := (abc_decomposition _ hW).2 π π 0 he
  simpa only [add_zero, zero_sub, neg_div] using And.intro hI hX

#print axioms MathlibExt.QuantumInformation.SingleQubitEuler.abc_decomposition
