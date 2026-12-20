/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.TransversalGate
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Transversal gate checks

Use permutation matrices for a bit flip on the first qubit and for a SWAP within a
single two-qubit block. Check the empty-group scalar convention as well.
-/

open Matrix MathlibExt.QuantumInformation.Finite
open scoped BigOperators Matrix

namespace TransversalGateTest

private def permUnitary {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) :
    Matrix.unitaryGroup α ℂ :=
  ⟨p.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]⟩

private theorem permUnitary_apply {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (a b : α) : (permUnitary p : Matrix α α ℂ) a b = if p a = b then 1 else 0 := by
  simp [permUnitary, PEquiv.toMatrix_apply, eq_comm]

private def bitFlip : Equiv.Perm Bool := Equiv.swap false true
private def flipFirst : Equiv.Perm (Bool × Bool) := Equiv.prodCongr bitFlip (Equiv.refl Bool)
private def twoSites : Bool × Bool ≃ (Fin 2 → Bool) := (finTwoArrowEquiv Bool).symm

-- The hand-computed columns in the order 00, 01, 10, 11 are 10, 11, 00, 01.
private theorem flipFirst_entries (a b : Bool × Bool) :
    (permUnitary flipFirst : Matrix (Bool × Bool) (Bool × Bool) ℂ) a b =
      (if a.1 ≠ b.1 then 1 else 0) * (if a.2 = b.2 then 1 else 0) := by
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
    simp [permUnitary_apply, flipFirst, bitFlip]

-- The witnesses on the first and second site are different.
private theorem flipFirst_transversal : IsTransversalGate twoSites (permUnitary flipFirst) := by
  apply (isTransversalGate_iff_entries _ _).2
  refine ⟨Fin.cons (permUnitary bitFlip) (fun _ ↦ 1), ?_⟩
  intro a b
  rw [flipFirst_entries, Fin.prod_univ_two]
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  cases a₀ <;> cases b₀ <;>
    simp [twoSites, finTwoArrowEquiv, permUnitary_apply, bitFlip, Matrix.one_apply]

-- The SWAP sends 00 to 00 and 01 to 10, not 01 to 00. The first two entries
-- force factors that would make the third nonzero in any sitewise product.
example : ¬ IsTransversalGate twoSites (permUnitary (Equiv.prodComm Bool Bool)) := by
  intro h
  obtain ⟨V, hV⟩ := (isTransversalGate_iff_entries _ _).1 h
  have h₀ := hV (false, false) (false, false)
  have h₁ := hV (true, false) (false, true)
  have h₂ := hV (false, false) (false, true)
  simp [twoSites, finTwoArrowEquiv, Fin.prod_univ_two, permUnitary_apply] at h₀ h₁ h₂
  rcases h₂ with hz | hz
  · simp [hz] at h₀
  · simp [hz] at h₁

-- The same SWAP is transversal on two one-qubit blocks: there is only one group,
-- containing the two corresponding qubits, so its factor can be SWAP itself.
example : IsTransversalGate (Equiv.funUnique (Fin 1) (Bool × Bool)).symm
    (permUnitary (Equiv.prodComm Bool Bool)) := by
  refine (isTransversalGate_iff_entries _ _).2 ⟨fun _ ↦ permUnitary (Equiv.prodComm Bool Bool), ?_⟩
  intro a b
  simp

private noncomputable def phaseError : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.diagonal fun a ↦ if a.1 then -1 else 1

private theorem phaseError_first_site (a b : Bool × Bool) :
    phaseError a b = ∏ i : Fin 2,
      (Function.update (fun _ : Fin 2 ↦ (1 : Matrix Bool Bool ℂ)) 0
        (Matrix.diagonal fun z : Bool ↦ if z then -1 else 1) i) (twoSites a i) (twoSites b i) := by
  rcases a with ⟨a₀, a₁⟩
  rcases b with ⟨b₀, b₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
    simp [phaseError, twoSites, finTwoArrowEquiv, Fin.prod_univ_two]

-- Independently, conjugating diag(1, 1, -1, -1) by the first-site flip negates it.
example : flipFirst.permMatrix ℂ * phaseError * (flipFirst.permMatrix ℂ)ᴴ = -phaseError := by
  ext ⟨a₀, a₁⟩ ⟨b₀, b₁⟩
  rw [Matrix.conjTranspose_permMatrix, PEquiv.mul_toMatrix_toPEquiv,
    PEquiv.toMatrix_toPEquiv_mul]
  cases a₀ <;> cases b₀ <;>
    simp [phaseError, flipFirst, bitFlip, Matrix.diagonal_apply, Matrix.submatrix_apply,
      Equiv.Perm.inv_def, apply_ite]

-- Public client: the conjugated phase error still admits a first-site representation.
example : ∃ B : Matrix Bool Bool ℂ, ∀ a b,
    (flipFirst.permMatrix ℂ * phaseError * (flipFirst.permMatrix ℂ)ᴴ) a b = ∏ i : Fin 2,
      (Function.update (fun _ : Fin 2 ↦ (1 : Matrix Bool Bool ℂ)) 0 B i)
        (twoSites a i) (twoSites b i) :=
  flipFirst_transversal.conjTranspose_preserves_group 0 _ phaseError_first_site

private def noSites : Unit ≃ (Fin 0 → Bool) where
  toFun _ i := i.elim0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun i ↦ i.elim0

example : IsTransversalGate noSites 1 := by
  refine (isTransversalGate_iff_entries _ _).2 ⟨fun i ↦ i.elim0, ?_⟩
  intro a b
  cases a; cases b
  simp

private def minusOne : Matrix.unitaryGroup Unit ℂ :=
  ⟨-1, by simp [Matrix.mem_unitaryGroup_iff']⟩

example : ¬ IsTransversalGate noSites minusOne := by
  intro h
  obtain ⟨V, hV⟩ := (isTransversalGate_iff_entries _ _).1 h
  have hscalar := hV () ()
  exact (by norm_num : (-1 : ℂ) ≠ 1) (by simpa [minusOne] using hscalar)

end TransversalGateTest
