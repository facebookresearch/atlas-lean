/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.BreitRabi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Spin-one-half tests for the Breit–Rabi formula -/

open Matrix WantedExt.Physics

-- With both spins one-half and A = 4, the zero-field mixed block has energies 1 and −3.
example (ε : ℂ) : Module.End.HasEigenvalue (toLin' !![-1, 2; 2, -1]) ε ↔ ε = 1 ∨ ε = -3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, mixed, _⟩ :=
    breit_rabi_formula 1 (by decide) 4 1 2 0 (by norm_num) (by norm_num)
  obtain ⟨block, _, spectrum⟩ := (mixed 0).2.2.2 0
  have h := spectrum ε
  rw [block, Fin.exists_fin_two] at h
  norm_num at h
  exact h

-- In a field B = 2 with gJ = 2 and gI = 0, the stretched energies split to 3 and −1.
-- The two indices in each product-basis ket are the nuclear and electronic indices, in order.
private def fieldHamiltonian : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := of fun p r =>
  let blocks : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) :=
    !![!![1, 0; 0, -1], !![0, 2; 0, 0]; !![0, 0; 2, 0], !![3, 0; 0, -3]]
  blocks p.1 r.1 p.2 r.2

example : fieldHamiltonian *ᵥ Pi.single (1, 0) 1 = (3 : ℂ) • Pi.single (1, 0) 1 ∧
    fieldHamiltonian *ᵥ Pi.single (0, 1) 1 = (-1 : ℂ) • Pi.single (0, 1) 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, stretched, _⟩ :=
    breit_rabi_formula 1 (by decide) 4 1 2 0 (by norm_num) (by norm_num)
  have up := (stretched 0).2.2 2
  have down := (stretched 1).2.2 2
  dsimp only at up down
  generalize hT : ((4 : ℂ) • _ + _ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = T at up down
  have h : T = fieldHamiltonian := by
    rw [← hT]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      norm_num [fieldHamiltonian, kroneckerMap_apply, diagonal_apply, one_apply]
  rw [h] at up down
  constructor
  · convert up using 1 <;> norm_num
  · convert down using 1 <;> norm_num
