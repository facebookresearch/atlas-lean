/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.QMA.BoundedDegreeLocalHamiltonian
import CSLibExt.Computability.Complexity.QuantumGates.GateAction
import Mathlib.LinearAlgebra.Eigenspace.Matrix

open Matrix
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open scoped BigOperators ComplexOrder MatrixOrder

private def emptyFamily : BoundedDegreeLocalHamiltonian 0 0 0 0 where
  support j := j.elim0
  support_card_le j := j.elim0
  localMatrix j := j.elim0
  local_nonneg j := j.elim0
  local_le_one j := j.elim0
  degree_le q := q.elim0

example : emptyFamily.matrix = 0 := emptyFamily.matrix_empty
example : emptyFamily.IsCommuting := emptyFamily.isCommuting_iff.mpr (fun i => i.elim0)

-- Two terms on the same qubit contribute two incidences, not one.
example (H : BoundedDegreeLocalHamiltonian 1 1 1 2)
    (hs : ∀ j, H.support j = {0}) : False := by
  have hd := H.degree_le 0
  simp [hs] at hd

example : emptyFamily.matrix = hamiltonian 0 [] :=
  BoundedDegreeLocalHamiltonian.matrix_eq_hamiltonian [] emptyFamily (fun j => j.elim0)

private def sites : Finset (Fin 1) := Finset.univ
private def bitOne (i : (sites : Finset (Fin 1))) : Fin 2 := qBit i.val 1

-- One term penalizes |1⟩ and annihilates |0⟩. Local bit labels use the register's indexing.
private noncomputable def projectorFamily : BoundedDegreeLocalHamiltonian 1 1 1 1 where
  support := fun _ => sites
  support_card_le := by simp [sites]
  localMatrix := fun _ => diagonal fun x => if x = bitOne then 1 else 0
  local_nonneg := by
    intro j
    apply (posSemidef_diagonal_iff.mpr fun x => ?_).nonneg
    split <;> simp
  local_le_one := by
    intro j
    apply Matrix.le_iff.mpr
    have hd : (1 : Matrix (sites → Fin 2) (sites → Fin 2) ℂ) -
        diagonal (fun x => if x = bitOne then 1 else 0) =
        diagonal (fun x => 1 - (if x = bitOne then 1 else 0)) := by
      ext x y
      by_cases h : x = y <;> simp [h]
    change ((1 : Matrix (sites → Fin 2) (sites → Fin 2) ℂ) -
      diagonal (fun x => if x = bitOne then 1 else 0)).PosSemidef
    rw [hd]
    apply posSemidef_diagonal_iff.mpr
    intro x
    change (0 : ℂ) ≤ 1 - (if x = bitOne then 1 else 0)
    split <;> simp
  degree_le := by simp [sites]

private noncomputable def diagonalPenalty : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun x => if x = 1 then 1 else 0

private theorem projector_matrix : projectorFamily.matrix = diagonalPenalty := by
  rw [projectorFamily.matrix_single]
  ext u v
  rw [projectorFamily.term_apply]
  have hrestrict (a b : Fin 2) :
      (fun i : sites => qBit i.val a.val) = (fun i : sites => qBit i.val b.val) ↔ a = b := by
    refine ⟨fun h => QuantumGates.fin_eq_of_qBit_eq (N := 1) fun i hi => ?_, by rintro rfl; rfl⟩
    exact congrFun h ⟨⟨i, hi⟩, Finset.mem_univ _⟩
  have hbit (a : Fin 2) : (fun i : sites => qBit i.val a.val) = bitOne ↔ a = 1 :=
    hrestrict a 1
  have hboth : ∀ i : Fin 1, i ∉ projectorFamily.support 0 →
      qBit i.val u.val = qBit i.val v.val := by
    intro i hi
    exact (hi (by change i ∈ sites; exact Finset.mem_univ _)).elim
  rw [ite_eq_left hboth]
  change (diagonal fun x => if x = bitOne then (1 : ℂ) else 0)
      (fun i : sites => qBit i.val u.val) (fun i : sites => qBit i.val v.val) =
    diagonalPenalty u v
  simp only [diagonalPenalty, Matrix.diagonal_apply, hrestrict, hbit]

private theorem projector_ground : IsLeast (spectrum ℝ projectorFamily.matrix) 0 := by
  refine ⟨?_, ?_⟩
  · rw [projector_matrix, ← spectrum.algebraMap_mem_iff ℂ, diagonalPenalty, spectrum_diagonal]
    exact ⟨0, by simp⟩
  · intro x hx
    exact (StarOrderedRing.nonneg_iff_spectrum_nonneg projectorFamily.matrix
      projectorFamily.matrix_posSemidef.isHermitian.isSelfAdjoint).mp
      projectorFamily.matrix_posSemidef.nonneg x hx

example : projectorFamily.IsCommuting := by
  apply projectorFamily.isCommuting_iff.mpr
  intro i j h
  exact (h (Subsingleton.elim i j)).elim

example : projectorFamily.FrustrationFree :=
  projectorFamily.frustrationFree_of_isLeast_zero projector_ground

-- Independent energy calculation on the excited-state projector and a threshold client.
example : projectorFamily.energy diagonalPenalty = 1 := by
  rw [projectorFamily.energy_eq_of_matrix_eq (ρ := diagonalPenalty) projector_matrix]
  simp [diagonalPenalty, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

example : ¬projectorFamily.RelativeEnergyAtMost diagonalPenalty (1 / 2) := by
  have hρ : diagonalPenalty.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro a
    split <;> simp
  have ht : diagonalPenalty.trace = 1 := by
    simp [diagonalPenalty, Matrix.trace_diagonal]
  rw [projectorFamily.relativeEnergyAtMost_iff hρ ht projector_ground,
    projectorFamily.energy_eq_of_matrix_eq (ρ := diagonalPenalty) projector_matrix]
  simp [diagonalPenalty, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  norm_num

-- One local identity on qubit 0 of a two-qubit register. Its full matrix is the identity,
-- but the local entry alone is always one, including when only spectator qubit 1 differs.
private noncomputable def spectatorFamily : BoundedDegreeLocalHamiltonian 2 1 1 1 where
  support := fun _ => {0}
  support_card_le := by simp
  localMatrix := fun _ => 1
  local_nonneg := fun _ => Matrix.PosSemidef.one.nonneg
  local_le_one := fun _ => le_rfl
  degree_le := fun _ => (Finset.card_filter_le _ _).trans (by simp)

example (u : Fin 4) : spectatorFamily.term 0 u u = 1 := by
  rw [spectatorFamily.term_apply]
  have h : ∀ i : Fin 2, i ∉ spectatorFamily.support 0 → qBit i.val u.val = qBit i.val u.val :=
    fun _ _ => rfl
  rw [ite_eq_left h]
  exact Matrix.one_apply_eq _

example (u : Fin 4) :
    spectatorFamily.term 0 u (QuantumGates.flipBit 2 1 u) = 0 := by
  rw [spectatorFamily.term_apply]
  apply ite_eq_right
  intro h
  have hout : (1 : Fin 2) ∉ spectatorFamily.support 0 := by
    change (1 : Fin 2) ∉ ({0} : Finset (Fin 2))
    decide
  have hflip := QuantumGates.qBit_flipBit_self (by decide : 1 < 2) u
  have htoggle : ∀ b : Fin 2, b ≠ b + 1 := by decide
  exact htoggle _ ((h 1 hout).trans hflip)
