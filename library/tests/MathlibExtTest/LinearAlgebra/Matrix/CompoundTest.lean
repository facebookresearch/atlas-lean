/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ExteriorPower.DeterminantalIdeal
import MathlibExt.LinearAlgebra.Matrix.Compound

/-! Concrete clients for compounds and the Cauchy–Binet identity. -/

open Set.powersetCard

private def upper : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 1]
private def diagonal : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 3]

-- The upper-right entries of the two products are 6 and 4. Transposition gives 0.
example :
    (Matrix.compound 1 upper * Matrix.compound 1 diagonal)
        (ofSingleton 0) (ofSingleton 1) = 6 := by
  rw [← Matrix.compound_mul, Matrix.compound_singleton_apply]
  norm_num [upper, diagonal, Matrix.mul_apply, Fin.sum_univ_two]

example :
    (Matrix.compound 1 diagonal * Matrix.compound 1 upper)
        (ofSingleton 0) (ofSingleton 1) = 4 := by
  rw [← Matrix.compound_mul, Matrix.compound_singleton_apply]
  norm_num [upper, diagonal, Matrix.mul_apply, Fin.sum_univ_two]

private theorem transpose_product_upper_right :
    (Matrix.compound 1 upper * Matrix.compound 1 diagonal).transpose
      (ofSingleton 0) (ofSingleton 1) = 0 := by
  rw [Matrix.transpose_apply, ← Matrix.compound_mul, Matrix.compound_singleton_apply]
  norm_num [upper, diagonal, Matrix.mul_apply, Fin.sum_univ_two]

example :
    Matrix.compound 2 upper (ofFinEmbEquiv (OrderEmbedding.id (Fin 2)))
        (ofFinEmbEquiv (OrderEmbedding.id (Fin 2))) = 1 := by
  rw [Matrix.compound_top_apply]
  norm_num [upper, Matrix.det_fin_two]

example : Matrix.compound 1 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
  Matrix.compound_one 1

example :
    Matrix.compound 0 upper ⟨∅, rfl⟩ ⟨∅, rfl⟩ = 1 :=
  Matrix.compound_zero_apply _ _ _

private theorem compound_mul_exceeds_middle_dimension
    (A : Matrix (Fin 3) (Fin 2) ℤ) (B : Matrix (Fin 2) (Fin 3) ℤ) :
    Matrix.compound 3 (A * B) (ofFinEmbEquiv (OrderEmbedding.id (Fin 3)))
      (ofFinEmbEquiv (OrderEmbedding.id (Fin 3))) = 0 := by
  have h : IsEmpty (Set.powersetCard (Fin 2) 3) :=
    not_nonempty_iff.mp (by
      rw [Set.powersetCard.nonempty_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num)
  rw [Matrix.compound_mul, Matrix.mul_apply, Finset.univ_eq_empty_iff.mpr h, Finset.sum_empty]

example (A : Matrix (Fin 3) (Fin 2) ℤ) :
    Matrix.compound 2 A =
      LinearMap.toMatrix ((Pi.basisFun ℤ (Fin 2)).exteriorPower 2)
        ((Pi.basisFun ℤ (Fin 3)).exteriorPower 2) (exteriorPower.map 2 (Matrix.toLin' A)) :=
  Matrix.compound_eq_toMatrix 2 A

private def rows (R : Type) [Zero R] [One R] : Matrix (Fin 2) (Fin 3) R :=
  !![1, 0, 1; 0, 1, 1]

private def cols : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 2, 1; 1, 0]

example :
    Matrix.compound 2 cols (ofFinEmbEquiv (Fin.succOrderEmb 2))
      (ofFinEmbEquiv (OrderEmbedding.id (Fin 2))) = -1 := by
  simp only [Matrix.compound_apply, Equiv.symm_apply_apply, Matrix.det_fin_two]
  change cols 1 0 * cols 2 1 - cols 1 1 * cols 2 0 = -1
  norm_num [cols]

example (A : Matrix (Fin 2) (Fin 1) ℤ) (B : Matrix (Fin 1) (Fin 2) ℤ) :
    (A * B).det = 0 := by
  have h : IsEmpty (Set.powersetCard (Fin 1) 2) :=
    not_nonempty_iff.mp (by
      rw [Set.powersetCard.nonempty_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num)
  rw [Matrix.det_mul_eq_sum_minors, Finset.univ_eq_empty_iff.mpr h, Finset.sum_empty]

example :
    (∑ s : Set.powersetCard (Fin 3) 2,
      ((rows ℤ).submatrix id (ofFinEmbEquiv.symm s)).det *
        (cols.submatrix (ofFinEmbEquiv.symm s) id).det) = -1 := by
  rw [← Matrix.det_mul_eq_sum_minors]
  norm_num [rows, cols, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]

example :
    (∑ s : Set.powersetCard (Fin 3) 2,
      ((rows ℝ).submatrix id (ofFinEmbEquiv.symm s)).det ^ 2) = 3 := by
  rw [← Matrix.gram_det_eq_sum_minors]
  simp only [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  norm_num [rows]

private theorem minorIdeal_eq_span_compound {R ι κ : Type*} [CommRing R]
    [LinearOrder ι] [LinearOrder κ] (k : ℕ) (A : Matrix ι κ R) :
    Matrix.minorIdeal k A = Ideal.span (Set.range fun st :
      Set.powersetCard ι k × Set.powersetCard κ k ↦ Matrix.compound k A st.1 st.2) := by
  have h : (fun st : Set.powersetCard ι k × Set.powersetCard κ k ↦
        Matrix.compound k A st.1 st.2)
      = (fun st ↦ (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm st.1)
          (Set.powersetCard.ofFinEmbEquiv.symm st.2)).det) := by
    funext st
    obtain ⟨s, t⟩ := st
    exact Matrix.compound_apply A s t
  rw [Matrix.minorIdeal_eq_span_ordered, h]
