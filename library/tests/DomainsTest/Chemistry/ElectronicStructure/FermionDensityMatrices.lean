/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ElectronicStructure.FermionDensityMatrices

/-!
# Checks for fermion density matrices on a finite-dimensional one-particle space
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.ElectronicStructure

-- One fermion in a one-dimensional space: the constant state 1 is a normalized pure state.
private theorem isFermionPureState_one : IsFermionPureState 0 1 (fun _ => 1) := by
  refine ⟨fun σ x => ?_, by simp⟩
  have hσ : σ = 1 := Equiv.ext fun i => Subsingleton.elim (α := Fin 1) _ _
  subst hσ
  simp

example : IsFermionPureState 0 1 (fun _ => 1) := isFermionPureState_one

-- The zero matrix has trace 0, so it is not a density matrix.
example (n d : ℕ) : ¬ IsFermionDensityMatrix n d 0 := by
  rintro ⟨-, h, -⟩
  simp at h

example (n d : ℕ) :
    fermionOneRDM (0 : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) = 0 := by
  ext i j
  simp [fermionOneRDM]

example (n d : ℕ) (Ψ : (Fin (n + 1) → Fin d) → ℂ) (x y : Fin (n + 1) → Fin d) :
    pureDensityMatrix Ψ x y = Ψ x * star (Ψ y) := by
  simp [pureDensityMatrix, Matrix.vecMulVec_apply]

-- The identity has the constant spectrum 1.
private theorem isOrderedSpectrum_one (d : ℕ) :
    IsOrderedSpectrum (1 : Matrix (Fin d) (Fin d) ℂ) (fun _ => 1) :=
  ⟨antitone_const, 1, Submonoid.one_mem _, by simp⟩

example (d : ℕ) : IsOrderedSpectrum (1 : Matrix (Fin d) (Fin d) ℂ) (fun _ => 1) :=
  isOrderedSpectrum_one d

-- The Slater determinant of one orbital in a one-dimensional space is 1.
example :
    slaterDeterminant (n := 0) (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => 0) (fun _ => 0) = 1 := by
  simp [slaterDeterminant, Matrix.det_unique]

-- One fermion in a one-dimensional space has the spectrum 1.
example : (fun _ => (1 : ℝ)) ∈ pureStateSpectra 0 1 := by
  refine ⟨fun _ => 1, isFermionPureState_one, ?_⟩
  have h : fermionOneRDM (pureDensityMatrix (n := 0) (d := 1) (fun _ => 1)) = 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [fermionOneRDM, pureDensityMatrix, Matrix.vecMulVec_apply]
  rw [h]
  exact isOrderedSpectrum_one 1

end Domains.Chemistry.ElectronicStructure
