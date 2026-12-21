/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.LanczosCyclicity
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the exact cyclic Lanczos characterization -/

open Matrix Submodule MathlibExt.Analysis.InnerProductSpace.Arnoldi

private abbrev V := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev b := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev J : Matrix (Fin 3) (Fin 3) ℝ := !![0, 3, 0; 3, 2, 4; 0, 4, 5]

-- A concrete unreduced Jacobi matrix is cyclic at its first coordinate vector.
example : span ℝ (Set.range (krylovVec J.toEuclideanLin (b 0) 3)) = ⊤ := by
  have hs : J.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [J]
  apply (cyclic_iff_exists_lanczos_basis (n := 2) (by simp) J.toEuclideanLin
    (isSymmetric_toEuclideanLin_iff.mpr hs) (b 0) (b.orthonormal.norm_eq_one 0)).mpr
  have entry (i j : Fin 3) : inner ℝ (b i) (J.toEuclideanLin (b j)) = J i j := by
    rw [← b.repr_apply_apply]
    simp [b, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  refine ⟨b, rfl, ?_, ?_⟩
  · intro i j h; rw [entry]
    have corners : ∀ i j : Fin 3, j.val + 1 < i.val ∨ i.val + 1 < j.val →
        (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by decide
    rcases corners i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro j; rw [entry]; fin_cases j <;> norm_num [J]

-- The initial direction also fixes a sign. Negative exchange sends e₀ to -e₁;
-- the positive subdiagonal therefore forces the next basis vector toward -e₁.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 0]
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    ∃ q : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      q 0 = e 0 ∧ 0 < inner ℝ (q 1) (A.toEuclideanLin (q 0)) ∧ inner ℝ (q 1) (e 1) < 0 := by
  intro A e
  have hs : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hmap : A.toEuclideanLin (e 0) = -e 1 := by
    ext i; fin_cases i <;> simp [A, e, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
  let f := krylovVec A.toEuclideanLin (e 0) 2
  have spans : span ℝ (Set.range f) = ⊤ := by
    apply top_unique; rw [← e.toBasis.span_eq]; apply span_le.mpr
    rintro _ ⟨i, rfl⟩; fin_cases i
    · exact subset_span ⟨0, by simp [f, krylovVec]⟩
    · have h : f 1 ∈ span ℝ (Set.range f) := subset_span ⟨1, rfl⟩
      have h' := (span ℝ (Set.range f)).neg_mem h
      simpa [f, krylovVec, hmap] using h'
  obtain ⟨q, h₀, _, pos⟩ := (cyclic_iff_exists_lanczos_basis (n := 1) (by simp) _
    (isSymmetric_toEuclideanLin_iff.mpr hs) (e 0) (e.orthonormal.norm_eq_one 0)).mp spans
  have hp := pos 0
  change 0 < inner ℝ (q 1) (A.toEuclideanLin (q 0)) at hp
  rw [h₀, hmap, inner_neg_right] at hp
  exact ⟨q, h₀, pos 0, neg_pos.mp hp⟩

-- A symmetric operator with an invariant starting line does not admit the required
-- basis in higher dimension: at the first step its subdiagonal coefficient is zero.
example (r : V) (hr : ‖r‖ = 1) :
    span ℝ (Set.range (krylovVec (1 : V →ₗ[ℝ] V) r 3)) ≠ ⊤ := by
  intro h
  have hs : (1 : V →ₗ[ℝ] V).IsSymmetric := fun _ _ ↦ rfl
  obtain ⟨q, _, _, pos⟩ := (cyclic_iff_exists_lanczos_basis (n := 2) (by simp) _ hs r hr).mp h
  have hp := pos 0
  change 0 < inner ℝ (q 1) (q 0) at hp
  rw [q.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)] at hp
  exact (lt_irrefl _ hp)
