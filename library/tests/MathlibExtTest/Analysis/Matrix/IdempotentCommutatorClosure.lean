/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.IdempotentCommutatorClosure
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A limit of idempotent commutators which is not a commutator

The eigenvalues $1,-1$ each occur twice. Only the first has a nontrivial Jordan block, so
an involution cannot exchange the eigenspaces. A second test has an unpaired zero in odd
dimension; the last test detects unequal algebraic multiplicities on a symmetric set of roots.
-/

open Polynomial Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix.IdempotentCommutator.Examples

private abbrev M := Matrix (Fin 4) (Fin 4) ℂ
private def T : M := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

private lemma tri : T.IsUpperTriangular := by
  intro i j lt; fin_cases i <;> fin_cases j <;> norm_num [T] at *

private lemma balanced_charpoly : T.charpoly = (X ^ 2 - 1) ^ 2 := by
  rw [charpoly_of_isUpperTriangular _ tri]; simp [T, Fin.prod_univ_succ]; ring

private lemma limit_case : T ∈ closure (commutators (Fin 4)) := by
  apply (mem_closure_iff _).mpr; intro z; rw [balanced_charpoly]; norm_num

private lemma minus_rank : (T - 1).rank = 3 := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let d : Fin 4 → ℂ := ![1, 0, -2, -2]
  have eq : (T - 1).submatrix (Equiv.refl _) e = diagonal d := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [T, d, e, submatrix_apply, Matrix.one_apply, diagonal_apply, Equiv.swap_apply_def]
  rw [← rank_submatrix (T - 1) (Equiv.refl _) e, eq, rank_diagonal, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  norm_num [d, Fin.sum_univ_succ]

private lemma plus_rank : (T + 1).rank = 2 := by
  let L : M := !![2, 1, 0, 0; 0, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  let d : Fin 4 → ℂ := ![1, 1, 0, 0]
  have eq : T + 1 = L * diagonal d := by
    ext i j; rw [mul_diagonal]; fin_cases i <;> fin_cases j <;> norm_num [L, T, d, Matrix.one_apply]
  have up : L.IsUpperTriangular := by
    intro i j lt; fin_cases i <;> fin_cases j <;> norm_num [L] at *
  have nz (i) : L.diag i ≠ 0 := by fin_cases i <;> norm_num [L, diag_apply]
  rw [eq, rank_mul_eq_right_of_isUpperTriangular _ _ up nz, rank_diagonal, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  norm_num [d, Fin.sum_univ_succ]

private lemma nullities : Module.finrank ℂ (LinearMap.ker (T - 1).mulVecLin) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (T + 1).mulVecLin) = 2 := by
  have rn (A : M) : A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 4 := by
    rw [← Matrix.finrank_range_mulVecLin]
    simpa only [Module.finrank_fin_fun] using A.mulVecLin.finrank_range_add_finrank_ker
  have m := rn (T - 1); have p := rn (T + 1); rw [minus_rank] at m; rw [plus_rank] at p; omega

private lemma not_exact : T ∉ commutators (Fin 4) := by
  intro h; obtain ⟨S, _, e⟩ := exists_involution_neg h
  have neg : S.val * (T - 1) * (↑S⁻¹ : M) = -(T + 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_one, Units.mul_inv]; abel
  have r := congrArg Matrix.rank neg
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp S⁻¹.isUnit),
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp S.isUnit),
    ← neg_one_smul ℂ (T + 1), rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num)), minus_rank, plus_rank] at r
  omega

example : T ∈ closure (commutators (Fin 4)) ∧ T ∉ commutators (Fin 4) ∧
    Module.finrank ℂ (LinearMap.ker (T - 1).mulVecLin) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (T + 1).mulVecLin) = 2 := ⟨limit_case, not_exact, nullities⟩

example : diagonal (![Complex.I, 0, -Complex.I] : Fin 3 → ℂ) ∈ closure (commutators (Fin 3)) := by
  apply (mem_closure_iff _).mpr; intro z
  simp [charpoly_diagonal, Fin.prod_univ_succ]; ring

example : diagonal (![1, 1, -1] : Fin 3 → ℂ) ∉ closure (commutators (Fin 3)) := by
  intro h; have p := (mem_closure_iff _).mp h 2
  norm_num [charpoly_diagonal, Fin.prod_univ_succ] at p

end Matrix.IdempotentCommutator.Examples
