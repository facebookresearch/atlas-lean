/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.KroneckerApproximationNormGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Five-by-five factors with different Frobenius and spectral winners -/

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius

namespace Matrix.KroneckerApproximation.NormGapTest

private abbrev J := Fin 5 × Fin 5
private abbrev Small := Matrix (Fin 5) (Fin 5) ℝ
private abbrev Big := Matrix J J ℝ
private noncomputable def E : Small := diagonal (fun i ↦ if i = 0 then 1 else 0)
private noncomputable def P : Small := 1 - E
private noncomputable def L : Big := (2 / 4 : ℝ) • (P ⊗ₖ P)
private noncomputable def T : Big := E ⊗ₖ E + L
private noncomputable def op (M : Big) : ℝ := ‖M.toEuclideanLin.toContinuousLinearMap‖

-- Test the public equality criterion with unrestricted factors, not just diagonal competitors.
private theorem optimal_iff (A B : Small) :
    1 ≤ ‖T - A ⊗ₖ B‖ ∧ (‖T - A ⊗ₖ B‖ = 1 ↔ A ⊗ₖ B = L) :=
  (frobenius_spectral_gap 4 (by decide)).2.2.2.2.1 A B

private theorem all_scales (t : ℝ) : op (T - t • L) = max 1 (|1 - t| * (1 / 2)) := by
  calc op (T - t • L) = max 1 (|1 - t| * (2 / 4)) :=
         (frobenius_spectral_gap 4 (by decide)).2.2.2.2.2.1 t
       _ = _ := by norm_num

-- Independent numeric checks: the spike has one unit entry, the block sixteen halves.
private def spike (i : J) : ℝ := if i = (0, 0) then 1 else 0
private noncomputable def block (i : J) : ℝ := if i.1 ≠ 0 ∧ i.2 ≠ 0 then 1 / 2 else 0

private theorem spike_diag : E ⊗ₖ E = diagonal spike := by
  rw [E, diagonal_kronecker_diagonal]
  congr 1
  funext ⟨i, j⟩
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [spike, hi, hj, Prod.mk.injEq]

private theorem p_diag : P = diagonal (fun i ↦ if i = 0 then (0 : ℝ) else 1) := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0 <;> simp [P, E, hi]
  · simp [P, E, h]

private theorem lead_diag : L = diagonal block := by
  rw [L, p_diag, diagonal_kronecker_diagonal, ← diagonal_smul]
  congr 1
  funext ⟨i, j⟩
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> norm_num [block, hi, hj]

private theorem frob_diag (v : J → ℝ) : ‖diagonal v‖ = Real.sqrt (∑ i, (v i) ^ 2) := by
  rw [frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private theorem sum_block_sq : ∑ i, (block i) ^ 2 = 4 := by
  rw [Fintype.sum_prod_type]
  norm_num [block, Fin.sum_univ_succ]

private theorem frobenius_lead_error : ‖T - L‖ = 1 := by
  rw [T, add_sub_cancel_right, spike_diag, frob_diag]
  simp [spike, ite_pow]

private theorem frobenius_spike_error : ‖T - E ⊗ₖ E‖ = 2 := by
  rw [T, add_sub_cancel_left, lead_diag, frob_diag, sum_block_sq]
  norm_num

private theorem spectral_diag (v : J → ℝ) : op (diagonal v) = ‖v‖ := l2_opNorm_diagonal v

private theorem spectral_lead_error : op (T - L) = 1 := by
  rw [T, add_sub_cancel_right, spike_diag, spectral_diag]
  refine le_antisymm ?_ ?_
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    by_cases h : i = (0, 0) <;> simp [spike, h]
  · calc (1 : ℝ) = ‖spike (0, 0)‖ := by norm_num [spike]
         _ ≤ _ := norm_le_pi_norm _ _

private theorem spectral_spike_error : op (T - E ⊗ₖ E) = 1 / 2 := by
  rw [T, add_sub_cancel_left, lead_diag, spectral_diag]
  refine le_antisymm ?_ ?_
  · apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro i
    unfold block
    split <;> norm_num
  · calc (1 / 2 : ℝ) = ‖block (1, 1)‖ := by norm_num [block]
         _ ≤ _ := norm_le_pi_norm _ _

-- Every Frobenius-winning product, even after rescaling, loses to the spike in spectral norm.
private theorem spectral_spike_lt_scaled_winner (A B : Small) (h : ‖T - A ⊗ₖ B‖ = 1) (t : ℝ) :
    op (T - E ⊗ₖ E) < op (T - t • (A ⊗ₖ B)) := by
  rw [((optimal_iff A B).2.mp h), spectral_spike_error, all_scales]
  exact lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) (le_max_left ..)

-- Factor pairs, in contrast to optimal products, are not unique.
private theorem distinct_factorizations :
    ((1 / 2 : ℝ) • P) ⊗ₖ P = L ∧ ((2 : ℝ) • P) ⊗ₖ ((1 / 4 : ℝ) • P) = L ∧
      (1 / 2 : ℝ) • P ≠ (2 : ℝ) • P ∧ P ≠ (1 / 4 : ℝ) • P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_kronecker, L]; norm_num
  · rw [smul_kronecker, kronecker_smul, smul_smul, L]; norm_num
  · intro h
    have := congrArg (fun M : Small ↦ M 1 1) h
    norm_num [p_diag, smul_apply] at this
  · intro h
    have := congrArg (fun M : Small ↦ M 1 1) h
    norm_num [p_diag, smul_apply] at this

-- A single product with a nonzero off-diagonal entry gives a third, strictly larger error.
private theorem nondiagonal_product_entry : ((E + single 0 1 1) ⊗ₖ E) (0, 0) (1, 0) = 1 := by
  norm_num [E, kroneckerMap_apply, diagonal_apply, single_apply]

private theorem frob_sq (M : Big) : ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.norm_eq_abs]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (norm_nonneg (M i j)) _

private theorem frob_sq_diag_sub_single (s t : J) (hst : s ≠ t) :
    ‖diagonal block - single s t 1‖ ^ 2 = 5 := by
  have entry (i j : J) : ((diagonal block - single s t 1 : Big) i j) ^ 2 =
      (if i = j then (block i) ^ 2 else 0) +
      (if s = i then (1 : ℝ) else 0) * (if t = j then 1 else 0) := by
    by_cases h : i = j <;> by_cases hs : s = i <;> by_cases ht : t = j <;> simp_all
  rw [frob_sq]
  simp_rw [entry, Finset.sum_add_distrib, ← Finset.mul_sum]
  norm_num [sum_block_sq]

private theorem frobenius_nondiagonal_error : ‖T - (E + single 0 1 1) ⊗ₖ E‖ = Real.sqrt 5 := by
  have hE : E = single 0 0 1 := by
    rw [E, ← diagonal_single]
    congr 1
    funext i
    by_cases h : i = 0 <;> simp [h]
  rw [T, add_kronecker, add_sub_add_left_eq_sub, lead_diag, hE, single_kronecker_single,
    mul_one, ← Real.sqrt_sq (norm_nonneg _), frob_sq_diag_sub_single _ _ (by decide)]

example : ‖T - L‖ < ‖T - (E + single 0 1 1) ⊗ₖ E‖ := by
  rw [frobenius_lead_error, frobenius_nondiagonal_error]
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

end Matrix.KroneckerApproximation.NormGapTest
