/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.NormalSquareBlocks

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.NormalSquareBlocks

private abbrev Form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :=
  ∃ (k : ℕ) (s : Fin k → NormalSquareBlock) (e : (Σ i, Fin (s i).size) ≃ Fin n)
    (U : unitaryGroup (Fin n) ℂ),
    A = Unitary.conjStarAlgAut ℂ _ U (reindex e e (blockDiagonal' fun i ↦ (s i).matrix))

private noncomputable def invol : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 1/2, 0]

-- A nonnormal involution has normal square and therefore admits the form.
example : ¬ IsStarNormal invol ∧ Form invol := by
  constructor
  · intro h
    have he : (involᴴ * invol) 0 0 = (invol * involᴴ) 0 0 :=
      congrFun (congrFun h.star_comm_self.eq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at he
    norm_num [invol, map_ofNat] at he
  · apply (isStarNormal_sq_iff_unitary_blockForm invol).mp
    have h : invol ^ 2 = 1 := by
      rw [sq]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        norm_num [invol, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    rw [h]; infer_instance

-- Zero is allowed on a plane's diagonal: such a block is nonzero but its square is zero.
example (r : {r : ℝ // 0 < r}) :
    (NormalSquareBlock.plane 0 r).matrix ≠ 0 ∧ (NormalSquareBlock.plane 0 r).matrix ^ 2 = 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (r.val : ℂ); 0, -0]
  have nz : B ≠ 0 := by
    intro h; have e := congrFun (congrFun h 0) 1
    exact r.property.ne' (by exact_mod_cast (show (r.val : ℂ) = 0 from e))
  have hz : B ^ 2 = 0 := by
    rw [sq B]; apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
      simp [B, Fin.sum_univ_two]
  exact ⟨nz, hz⟩

private def shift : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

-- Nilpotence alone is not enough: the length-three Jordan shift has a nonnormal square.
example : ¬ Form shift := by
  intro h; have hn := (isStarNormal_sq_iff_unitary_blockForm shift).mpr h
  let T : Matrix (Fin 3) (Fin 3) ℂ := shift ^ 2
  have e : (Tᴴ * T) 0 0 = (T * Tᴴ) 0 0 := congrFun (congrFun hn.star_comm_self.eq 0) 0
  simp only [T, sq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ] at e
  norm_num [shift] at e

end MathlibExtTest.LinearAlgebra.Matrix.NormalSquareBlocks
