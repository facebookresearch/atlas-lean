/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.LinearAlgebra.Matrix.TensorGSVDComplete

namespace MetaMathlibExt.TensorGSVDCompleteTest

open Matrix

private theorem rank_diagonal_pos {J : Type*} [Fintype J] [DecidableEq J]
    (d : J → ℝ) (hd : ∀ j, d j ≠ 0) : (diagonal d).rank = Fintype.card J := by
  have hdet : IsUnit (diagonal d).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hd j
  have h := Matrix.rank_mul_eq_left_of_isUnit_det (A := diagonal d) (B := (1 : Matrix J J ℝ)) hdet
  simpa only [Matrix.one_mul, Matrix.rank_one] using h

-- Nonzero positive test for `Matrix.GSVD.exists_antitone`.
example :
    ∃ g : Matrix.GSVD (diagonal (![(1 : ℝ), 3])) (diagonal (![(2 : ℝ), 1])),
      Antitone fun a => g.σ₁ a / g.σ₂ a := by
  apply Matrix.GSVD.exists_antitone
  · exact rank_diagonal_pos _ (by intro j; fin_cases j <;> norm_num)
  · exact rank_diagonal_pos _ (by intro j; fin_cases j <;> norm_num)

-- Nonzero positive test for `Matrix.GSVD.unique_blocks`.
example :
    ∃ (e : Equiv.Perm (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      Qᵀ * Q = 1 ∧ (Q (e 0) 0 = 1 ∨ Q (e 0) 0 = -1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![6, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let g : Matrix.GSVD A B :=
    { left₁ := 1
      left₂ := 1
      right := 1
      σ₁ := ![6, 2]
      σ₂ := ![2, 1]
      gram₁ := by simp
      gram₂ := by simp
      normalized := fun j => by fin_cases j <;> simp [Fin.sum_univ_two]
      pos₁ := fun j => by fin_cases j <;> norm_num
      pos₂ := fun j => by fin_cases j <;> norm_num
      decomp₁ := by simp [A]
      decomp₂ := by simp [B] }
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]
  have hS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  let f : Matrix.GSVD A B :=
    { left₁ := S
      left₂ := S
      right := ⟨S, S, hS, hS⟩
      σ₁ := ![6, 2]
      σ₂ := ![2, 1]
      gram₁ := by simpa [S] using hS
      gram₂ := by simpa [S] using hS
      normalized := fun j => by fin_cases j <;> simp [S, Fin.sum_univ_two]
      pos₁ := fun j => by fin_cases j <;> norm_num
      pos₂ := fun j => by fin_cases j <;> norm_num
      decomp₁ := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, S, Matrix.mul_apply, Fin.sum_univ_two]
      decomp₂ := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [B, S, Matrix.mul_apply, Fin.sum_univ_two] }
  obtain ⟨e, Q, hrat, hQtQ, -, -, -, -, hpm⟩ := Matrix.GSVD.unique_blocks g f
  refine ⟨e, Q, hQtQ, hpm 0 fun i hi => ?_⟩
  generalize hj : e 0 = j at hi ⊢
  fin_cases i <;> fin_cases j <;> simp [g] at hi ⊢ <;> norm_num at hi

-- Nonzero positive test for `TensorGSVD.exists_multiPair`.
example :
    let d : Fin 1 → ℕ := fun _ => 2
    let A : Matrix (Fin 2) ((j : Fin 1) → Fin (d j)) ℝ :=
      Matrix.of fun k p => if k = p 0 then 2 else 0
    let B : Matrix (Fin 2) ((j : Fin 1) → Fin (d j)) ℝ :=
      Matrix.of fun h p => if h = p 0 then 3 else 0
    Nonempty (TensorGSVD.MultiPair A B) := by
  intro d A B
  let e : ((j : Fin 1) → Fin (d j)) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
  have hA_eq : A = (diagonal (![(2 : ℝ), 2])).submatrix (Equiv.refl _) e := by
    ext k p
    change (if k = p 0 then 2 else 0) = diagonal (![(2 : ℝ), 2]) k (p 0)
    generalize hj : p 0 = j
    fin_cases k <;> fin_cases j <;> simp
  have hB_eq : B = (diagonal (![(3 : ℝ), 3])).submatrix (Equiv.refl _) e := by
    ext h p
    change (if h = p 0 then 3 else 0) = diagonal (![(3 : ℝ), 3]) h (p 0)
    generalize hj : p 0 = j
    fin_cases h <;> fin_cases j <;> simp
  have hA : A.rank = Fintype.card ((j : Fin 1) → Fin (d j)) := by
    rw [hA_eq, Matrix.rank_submatrix, rank_diagonal_pos _ (by intro j; fin_cases j <;> norm_num)]
    simp [d]
  have hB : B.rank = Fintype.card ((j : Fin 1) → Fin (d j)) := by
    rw [hB_eq, Matrix.rank_submatrix, rank_diagonal_pos _ (by intro j; fin_cases j <;> norm_num)]
    simp [d]
  have hxA : ∀ i : Fin 1, (TensorGSVD.columnMode A i).rank = d i := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    let er : Fin 2 × ((j : {j : Fin 1 // j ≠ 0}) → Fin (d j.1)) ≃ Fin 2 :=
      { toFun := Prod.fst
        invFun := fun k => (k, fun j => False.elim (j.2 (Subsingleton.elim _ _)))
        left_inv := fun p =>
          Prod.ext rfl (funext fun j => False.elim (j.2 (Subsingleton.elim _ _)))
        right_inv := fun _ => rfl }
    have hcm : TensorGSVD.columnMode A 0 =
        (diagonal (![(2 : ℝ), 2])).submatrix er (Equiv.refl _) := by
      ext p b
      rcases p with ⟨k, r⟩
      fin_cases k <;> fin_cases b <;> simp [TensorGSVD.columnMode, A, er]
    rw [hcm, Matrix.rank_submatrix, rank_diagonal_pos _ (by intro j; fin_cases j <;> norm_num)]
    simp [d]
  have hxB : ∀ i : Fin 1, (TensorGSVD.columnMode B i).rank = d i := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    let er : Fin 2 × ((j : {j : Fin 1 // j ≠ 0}) → Fin (d j.1)) ≃ Fin 2 :=
      { toFun := Prod.fst
        invFun := fun k => (k, fun j => False.elim (j.2 (Subsingleton.elim _ _)))
        left_inv := fun p =>
          Prod.ext rfl (funext fun j => False.elim (j.2 (Subsingleton.elim _ _)))
        right_inv := fun _ => rfl }
    have hcm : TensorGSVD.columnMode B 0 =
        (diagonal (![(3 : ℝ), 3])).submatrix er (Equiv.refl _) := by
      ext p b
      rcases p with ⟨k, r⟩
      fin_cases k <;> fin_cases b <;> simp [TensorGSVD.columnMode, B, er]
    rw [hcm, Matrix.rank_submatrix, rank_diagonal_pos _ (by intro j; fin_cases j <;> norm_num)]
    simp [d]
  exact TensorGSVD.exists_multiPair d A B hA hB hxA hxB

-- Negative boundary test: dropping `hA` (`A.rank = Fintype.card J`) breaks `exists_antitone`.
-- With `A = diag(1, 0)` (rank 1 ≠ 2) and `B = I₂` (rank 2), no normalized GSVD exists.
example :
    ¬ ∃ g : Matrix.GSVD (diagonal (![(1 : ℝ), 0])) (1 : Matrix (Fin 2) (Fin 2) ℝ),
      Antitone fun a => g.σ₁ a / g.σ₂ a := by
  rintro ⟨g, -⟩
  have hrank : (diagonal (![(1 : ℝ), 0])).rank = 2 := by
    simpa using g.full_rank.1
  have hker : (LinearMap.ker (diagonal (![(1 : ℝ), 0])).mulVecLin) ≠ ⊥ := by
    intro hbot
    have hmem : (![(0 : ℝ), 1]) ∈ LinearMap.ker (diagonal (![(1 : ℝ), 0])).mulVecLin := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal]
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrFun hmem 1
    norm_num at h1
  have hrk := LinearMap.finrank_range_add_finrank_ker (diagonal (![(1 : ℝ), 0])).mulVecLin
  have hdom : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have hrange : Module.finrank ℝ (LinearMap.range (diagonal (![(1 : ℝ), 0])).mulVecLin) = 2 := by
    rw [Matrix.finrank_range_mulVecLin, hrank]
  have h0 : Module.finrank ℝ (LinearMap.ker (diagonal (![(1 : ℝ), 0])).mulVecLin) = 0 := by
    rw [hrange] at hrk
    change 2 + Module.finrank ℝ (LinearMap.ker (diagonal (![(1 : ℝ), 0])).mulVecLin) =
      Module.finrank ℝ (Fin 2 → ℝ) at hrk
    rw [hdom] at hrk
    omega
  exact hker (Submodule.finrank_eq_zero.mp h0)

end MetaMathlibExt.TensorGSVDCompleteTest
