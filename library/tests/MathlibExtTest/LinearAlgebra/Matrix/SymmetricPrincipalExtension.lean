/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SymmetricPrincipalExtension
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Characteristic-two and singular matrix tests -/

namespace SymmetricPrincipalExtensionTest

open Matrix

private def swapMatrix : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]

private theorem swap_symmetric : swapMatrix.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem swap_nonsingular : swapMatrix.det ≠ 0 := by
  rw [Matrix.det_fin_two]
  change (0 : ZMod 2) * 0 - 1 * 1 ≠ 0
  simp

private theorem det_empty_ne_zero {ι K : Type*} [Field K] [DecidableEq ι] (A : Matrix ι ι K) :
    (A.submatrix ((↑) : (∅ : Finset ι) → ι) ((↑) : (∅ : Finset ι) → ι)).det ≠ 0 := by
  rw [Matrix.det_isEmpty]
  exact one_ne_zero

-- A single coordinate cannot work, but the theorem allows two coordinates at once.
private theorem swap_requires_two {t : Finset (Fin 2)} (ht : (0 : Fin 2) ∈ t)
    (hd : (swapMatrix.submatrix ((↑) : t → Fin 2) ((↑) : t → Fin 2)).det ≠ 0) :
    t.card = 2 := by
  have hpos := Finset.card_pos.mpr ⟨0, ht⟩
  have hcap := Finset.card_le_univ t
  have hone : t.card ≠ 1 := by
    intro h
    let e := t.equivFin.trans (finCongr h)
    have hz := Matrix.det_submatrix_equiv_self e.symm
      (swapMatrix.submatrix ((↑) : t → Fin 2) ((↑) : t → Fin 2))
    rw [Matrix.det_fin_one] at hz
    have hdiag (i : Fin 2) : swapMatrix i i = 0 := by
      fin_cases i <;> rfl
    change swapMatrix (e.symm 0).val (e.symm 0).val = _ at hz
    exact hd (hz.symm.trans (hdiag _))
  simp only [Fintype.card_fin] at hcap
  omega

-- Exercise both APIs without forcing the elaborator to unfold the field instances of `ZMod 2`.
private theorem extension_from_empty {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (hs : A.IsSymm) (hA : A.det ≠ 0) :
    ∃ t : Finset (Fin 2), (0 : Fin 2) ∈ t ∧
      (A.submatrix ((↑) : t → Fin 2) ((↑) : t → Fin 2)).det ≠ 0 := by
  obtain ⟨t, -, ht, -, hdet⟩ := Matrix.IsSymm.exists_nonsingular_principalExtension
    (K := K) (ι := Fin 2) (A := A) hs hA ∅ (det_empty_ne_zero A) (x := 0)
    (Finset.notMem_empty _)
  exact ⟨t, ht, hdet⟩

example : ∃ t : Finset (Fin 2), (0 : Fin 2) ∈ t ∧ t.card = 2 := by
  obtain ⟨t, ht, hdet⟩ := extension_from_empty swapMatrix swap_symmetric swap_nonsingular
  exact ⟨t, ht, swap_requires_two ht hdet⟩

-- Protect the first coordinate of a diagonal 1-block followed by a swap block.
private def protectedSwap : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

example : ∃ t : Finset (Fin 3), (0 : Fin 3) ∈ t ∧ t ≠ Finset.univ ∧
    (Finset.univ \ t).card ≤ 2 ∧
    (protectedSwap.submatrix ((↑) : t → Fin 3) ((↑) : t → Fin 3)).det ≠ 0 := by
  have hs : protectedSwap.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA : protectedSwap.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    decide
  let s : Finset (Fin 3) := {0}
  have hdet : (protectedSwap.submatrix ((↑) : s → Fin 3) ((↑) : s → Fin 3)).det ≠ 0 := by
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp [s]) ⟨0, by simp [s]⟩]
    exact one_ne_zero
  obtain ⟨t, hst, ht, hc, hd⟩ := hs.exists_nonsingular_principalDeletion hA s (by decide) hdet
  exact ⟨t, hst (Finset.mem_singleton_self 0), ht, hc, hd⟩

-- Every single deletion outside the protected set makes this matrix singular.
example (i : Fin 3) (hi : i ≠ 0) :
    (protectedSwap.submatrix i.succAbove i.succAbove).det = 0 := by
  fin_cases i
  · exact (hi rfl).elim
  · rw [Matrix.det_fin_two]
    decide
  · rw [Matrix.det_fin_two]
    decide

-- The ambient matrix and the protected singleton are both singular.
private def singularSwap : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

example : singularSwap.det = 0 := by
  rw [Matrix.det_fin_three]
  decide

example : ∃ t : Finset (Fin 3), ({0} : Finset (Fin 3)) ⊂ t ∧
    Submodule.span (ZMod 2) (singularSwap.col '' (t : Set (Fin 3))) =
      Submodule.span (ZMod 2) (Set.range singularSwap.col) ∧
    (singularSwap.submatrix ((↑) : t → Fin 3) ((↑) : t → Fin 3)).det ≠ 0 := by
  have hs : singularSwap.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  let s : Finset (Fin 3) := {0}
  have hi : LinearIndepOn (ZMod 2) singularSwap.col (s : Set (Fin 3)) := by
    rw [show (s : Set (Fin 3)) = {0} by simp [s], linearIndepOn_singleton_iff]
    intro h
    have h1 := congrFun h 1
    change (1 : ZMod 2) = 0 at h1
    exact one_ne_zero h1
  obtain ⟨t, hst, -, hspan, hd⟩ := hs.exists_nonsingular_principal_of_linearIndepOn s hi
  refine ⟨t, Finset.ssubset_iff_subset_ne.mpr ⟨hst, ?_⟩, hspan, hd⟩
  rintro rfl
  apply hd
  rw [Matrix.det_eq_elem_of_card_eq_one (by simp) ⟨0, by simp⟩]
  rfl

#print axioms Matrix.IsSymm.exists_nonsingular_principalExtension
#print axioms Matrix.det_principal_compl_eq_det_mul_det_inv
#print axioms Matrix.IsSymm.exists_nonsingular_principalDeletion
#print axioms Matrix.IsSymm.exists_nonsingular_principal_of_linearIndepOn

end SymmetricPrincipalExtensionTest
