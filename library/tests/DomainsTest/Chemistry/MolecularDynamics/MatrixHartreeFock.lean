/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.MolecularDynamics.MatrixHartreeFock
import Mathlib.Tactic

/-!
# Checks for Hartree–Fock theory in a finite basis

The identity of one orbital is the projector of one electron and the zero matrix is not; the
Fock matrix without two-electron part is the core matrix; the two-state energy on exact
matrices.
-/

namespace DomainsTest.Chemistry.MolecularDynamics.MatrixHartreeFock

open Domains.Chemistry.MolecularDynamics

example : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ densityProjectors 1 1 :=
  ⟨Matrix.isSymm_one, by simp, by simp⟩

example : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∉ densityProjectors 1 1 := by
  rintro ⟨-, -, h⟩
  simp at h

-- Rank-one projector onto the first of two orbitals.
example : (Matrix.diagonal ![(1 : ℝ), 0]) ∈ densityProjectors 2 1 := by
  refine ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp
  · simp [Matrix.trace_diagonal, Fin.sum_univ_two]

example (h D : Matrix (Fin 2) (Fin 2) ℝ) : fockMatrix h 0 D = h := by
  simp [fockMatrix]

example (D : Matrix (Fin 2) (Fin 2) ℝ) : fockMatrix 0 LinearMap.id D = D := by
  simp [fockMatrix]

-- With core matrix 1 and no two-electron part, both one-electron traces count once each.
example : twoStateEnergy (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 = 2 := by
  simp [twoStateEnergy]
  norm_num

-- With no core matrix and two-electron part the identity, only the coupling trace counts.
example : twoStateEnergy (0 : Matrix (Fin 1) (Fin 1) ℝ) LinearMap.id 1 1 = 1 := by
  simp [twoStateEnergy]

end DomainsTest.Chemistry.MolecularDynamics.MatrixHartreeFock
