/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.LoewnerAntilattice

open Matrix
open scoped MatrixOrder ComplexOrder

namespace MathlibExtTest.LinearAlgebra.Matrix.LoewnerAntilattice

-- On any fixed trace slice of the Hermitian matrices a pair has an infimum in the full
-- Hermitian order only when the two matrices agree. In particular this applies to density matrices.
example {K n : Type*} [RCLike K] [Fintype n] (A B : selfAdjoint (Matrix n n K))
    (htr : A.val.trace = B.val.trace) : (∃ C, IsGLB {A, B} C) ↔ A = B := by
  rw [exists_isGLB_pair_iff_comparable]
  have eq_of_le {X Y : selfAdjoint (Matrix n n K)} (h : X ≤ Y) (ht : X.val.trace = Y.val.trace) :
      X = Y := by
    have hp : (Y.val - X.val).PosSemidef := Matrix.le_iff.mp h
    have hz : Y.val - X.val = 0 := hp.trace_eq_zero_iff.mp (by rw [trace_sub, ht, sub_self])
    exact Subtype.ext (sub_eq_zero.mp hz).symm
  exact ⟨fun h ↦ h.elim (fun h ↦ eq_of_le h htr) (fun h ↦ (eq_of_le h htr.symm).symm),
    fun h ↦ Or.inl h.le⟩

-- The two coordinate projections commute, and zero is their only positive semidefinite common
-- lower bound. Nevertheless there is no infimum among *all* Hermitian lower bounds.
example : let P : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨diagonal ![1, 0], isHermitian_diagonal _⟩
    let Q : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨diagonal ![0, 1], isHermitian_diagonal _⟩
    IsGreatest {X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) | 0 ≤ X ∧ X ≤ P ∧ X ≤ Q} 0 ∧
      ¬∃ C, IsGLB {P, Q} C := by
  intro P Q
  have diag_le {X Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ)} (h : X ≤ Y) (i : Fin 2) :
      X.val i i ≤ Y.val i i := by
    have H := (Matrix.le_iff.mp h).diag_nonneg (i := i)
    exact sub_nonneg.mp H
  constructor
  · refine ⟨⟨le_rfl, ?_, ?_⟩, ?_⟩
    · exact (PosSemidef.diagonal (d := (![1, 0] : Fin 2 → ℝ))
        (by intro i; fin_cases i <;> norm_num)).nonneg
    · exact (PosSemidef.diagonal (d := (![0, 1] : Fin 2 → ℝ))
        (by intro i; fin_cases i <;> norm_num)).nonneg
    rintro X ⟨hX, hp, hq⟩
    have hz : (X : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hX
    have h₀ : X.val 0 0 = 0 := (diag_le hq 0).antisymm hz.diag_nonneg
    have h₁ : X.val 1 1 = 0 := (diag_le hp 1).antisymm hz.diag_nonneg
    apply le_of_eq; apply Subtype.ext; apply hz.trace_eq_zero_iff.mp
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, h₀, h₁]
  · rw [exists_isGLB_pair_iff_comparable]
    rintro (hp | hq)
    · have H := diag_le hp 0; norm_num [P, Q] at H
    · have H := diag_le hq 1; norm_num [P, Q] at H

end MathlibExtTest.LinearAlgebra.Matrix.LoewnerAntilattice
