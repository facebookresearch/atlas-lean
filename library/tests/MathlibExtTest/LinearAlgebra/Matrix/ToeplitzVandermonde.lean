/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ToeplitzVandermonde
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Recovering two distinct frequencies from three complex moments -/

open Matrix MetaMathlibExt Complex Finset
open scoped ComplexOrder

namespace ToeplitzVandermondeTest

private abbrev V : Matrix (Fin 3) (Fin 2) ℂ := !![1, 1; 1, I; 1, -1]
private abbrev T : Matrix (Fin 3) (Fin 3) ℂ := V * diagonal (![2, 3] : Fin 2 → ℂ) * Vᴴ

private lemma data (i j : Fin 3) : T i j = 2 + 3 * I ^ i.val * star (I ^ j.val) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [T, V, Matrix.mul_apply, Fin.sum_univ_two, RCLike.star_def, diagonal,
      vecHead, vecTail] <;> ring

private lemma rank_two : T.rank = 2 := by
  have upper : T.rank ≤ 2 := (rank_mul_le_left (V * diagonal (![2, 3] : Fin 2 → ℂ)) Vᴴ).trans
    ((rank_le_card_width (V * diagonal (![2, 3] : Fin 2 → ℂ))).trans_eq (Fintype.card_fin 2))
  have lower := T.rank_submatrix_le (Fin.castSucc (n := 2)) Fin.castSucc
  have hd : (T.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
    rw [det_fin_two]; simp only [submatrix_apply, data, Fin.val_castSucc]
    norm_num [RCLike.star_def, mul_add, add_mul, Complex.I_mul_I]; ring_nf; norm_num
  rw [rank_of_det_ne_zero hd, Fintype.card_fin] at lower
  exact le_antisymm upper lower

-- A competing two-atom positive representation must place exactly these weights at 1 and i.
example (q : ℂ →₀ ℝ) (card : q.support.card = 2)
    (hq : ∀ z ∈ q.support, ‖z‖ = 1 ∧ 0 < q z)
    (eq : ∀ i j : Fin 3, T i j = ∑ z ∈ q.support, (q z : ℂ) * z ^ i.val * star (z ^ j.val)) :
    q 1 = 2 ∧ q I = 3 := by
  classical
  have ps : T.PosSemidef := by
    apply PosSemidef.mul_mul_conjTranspose_same
    apply posSemidef_diagonal_iff.mpr; intro k; fin_cases k <;> norm_num
  have realPart : IsToeplitzMatrix (T.map Complex.re) := by
    refine ⟨fun d ↦ if d = 0 then 5 else if d = 2 ∨ d = -2 then -1 else 2, ?_⟩
    intro i j; change (T i j).re = _; rw [data]; fin_cases i <;> fin_cases j <;>
      norm_num [RCLike.star_def, Complex.mul_re, Complex.mul_im]
  have imagPart : IsToeplitzMatrix (T.map Complex.im) := by
    refine ⟨fun d ↦ if d = 1 then 3 else if d = -1 then -3 else 0, ?_⟩
    intro i j; change (T i j).im = _; rw [data]; fin_cases i <;> fin_cases j <;>
      norm_num [RCLike.star_def, Complex.mul_re, Complex.mul_im]
  have unique := existsUnique_vandermonde_of_posSemidef_toeplitz T ps realPart imagPart
    (by rw [rank_two]; decide)
  let p : ℂ →₀ ℝ := Finsupp.single 1 2 + Finsupp.single I 3
  have ne : (1 : ℂ) ≠ I := by intro h; have := congrArg Complex.re h; norm_num at this
  have supp : p.support = {1, I} := by
    rw [Finsupp.support_add_eq
      ((Finsupp.support_single_disjoint (by norm_num) (by norm_num)).2 ne)]
    simp
  have at₁ : p 1 = 2 := by simp [p, ne.symm]
  have atI : p I = 3 := by simp [p, ne]
  have ident : q = p := by
    apply unique.unique ⟨card.trans rank_two.symm, hq, eq⟩
    refine ⟨by simp [supp, ne, rank_two], ?_, ?_⟩
    · intro z hz; rw [supp, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> norm_num [at₁, atI]
    · intro i j; rw [data, supp, sum_insert (by simp [ne]), sum_singleton, at₁, atI]; simp
  rw [ident]; exact ⟨at₁, atI⟩

-- Without rank deficiency even the order-one identity leaves its single frequency undetermined.
example : ∃ p q : ℂ →₀ ℝ, p ≠ q ∧ ∀ i j : Fin 1,
    (∑ z ∈ p.support, (p z : ℂ) * z ^ i.val * star (z ^ j.val)) = 1 ∧
    (∑ z ∈ q.support, (q z : ℂ) * z ^ i.val * star (z ^ j.val)) = 1 := by
  classical
  refine ⟨Finsupp.single 1 1, Finsupp.single (-1) 1, ?_, ?_⟩
  · intro h; have := congrArg (fun f : ℂ →₀ ℝ ↦ f 1) h; norm_num [Finsupp.single_apply] at this
  · intro i j; fin_cases i; fin_cases j; norm_num

end ToeplitzVandermondeTest
