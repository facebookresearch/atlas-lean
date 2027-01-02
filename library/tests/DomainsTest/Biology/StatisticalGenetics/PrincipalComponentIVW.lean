/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PrincipalComponentIVW
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Domains.Biology.StatisticalGenetics.PrincipalComponentIVW

private noncomputable def corr : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/2; 1/2, 1]

private theorem corr_symm : corr.IsSymm := by
  apply IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

-- Equal standardized exposures (1,2)/(1,2) leave the correlation weights unchanged, whereas
-- the covariance has unequal marginal variances. Confusing these two matrices changes the slope.
example : weightedCorrelation ![1, 2] ![1, 2] corr 0 1 = 1/2 ∧
    outcomeCov ![1, 2] corr 0 1 = 1 := by norm_num [weightedCorrelation, outcomeCov, corr]

-- The full PCA path, without computing a particular eigenbasis, recovers correlated GLS.
example : pcIVW ![1, 2] ![2, -1] ![1, 2] corr_symm (le_refl 2) = 3/4 := by
  rw [pcIVW_full]
  have hinv : (outcomeCov ![1, 2] corr)⁻¹ = !![4/3, -(1/3); -(1/3), 1/3] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, outcomeCov, corr, Matrix.one_apply]
  norm_num [correlatedIVW, hinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- With zero exposure signal there is no positive weighted variance to explain. The explicit
-- no-crossing convention retains all coordinates rather than dividing by zero.
example : componentCount (0 : Fin 2 → ℝ) ![1, 2] corr_symm (99/100) = Fin.last 2 := by
  have hzero : weightedCorrelation (0 : Fin 2 → ℝ) ![1, 2] corr = 0 := by
    ext i j
    simp [weightedCorrelation]
  simp [componentCount, hzero]

-- Retaining no directions carries no information, even with nonzero original associations.
example : pcIVW ![1, 2] ![2, -1] ![1, 2] corr_symm (Nat.zero_le 2) = 0 := by
  rw [pcIVW_eq_compressed]
  simp [correlatedIVW, dotProduct]

-- The weighted matrix here equals corr, with leading line spanned by (1,1). Reason about
-- the line, not the arbitrary sign chosen by the eigensolver.
private abbrev x : Fin 2 → ℝ := ![1, 2]
private noncomputable abbrev psi := weightedCorrelation x x corr
private noncomputable abbrev frame {k : ℕ} (hk : k ≤ 2) := pcLoadings x x corr_symm hk
private noncomputable abbrev mass (n : Fin 3) :=
  let W := frame (Nat.le_of_lt_succ n.isLt)
  (Wᵀ * psi * W).trace

private theorem total_mass : psi.trace = 2 := by
  norm_num [psi, x, weightedCorrelation, corr, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private theorem trace_at_line (U : Matrix (Fin 2) (Fin 1) ℝ) :
    (Uᵀ * psi * U).trace = U 0 0 ^ 2 + U 1 0 ^ 2 + U 0 0 * U 1 0 := by
  norm_num [psi, x, weightedCorrelation, corr, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two]
  ring

private theorem leading_line : ∃ a : ℝ, frame (by decide : 1 ≤ 2) = !![a; a] ∧ a ^ 2 = 1/2 := by
  let W := frame (by decide : 1 ≤ 2)
  let Q := weightedHermitian x x corr_symm
  have hon : Wᵀ * W = 1 := Q.leadingFrame_orthonormal _
  have hnorm := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hon
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq] at hnorm
  let c : ℝ := √(1/2)
  have hc : c ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  let U : Matrix (Fin 2) (Fin 1) ℝ := !![c; c]
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith [hc]
  have h := Q.trace_le_sum_eigenvalues (by decide : 1 ≤ 2) hU
  rw [← Q.trace_leadingFrame (by decide : 1 ≤ 2)] at h
  change (Uᵀ * psi * U).trace ≤ (Wᵀ * psi * W).trace at h
  rw [trace_at_line, trace_at_line] at h
  change c ^ 2 + c ^ 2 + c * c ≤ _ at h
  have hab : W 0 0 = W 1 0 := by
    by_contra hne
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  refine ⟨W 0 0, ?_, by rw [← hab] at hnorm; nlinarith⟩
  change W = _
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact hab.symm

private theorem first_mass : mass 1 = 3/2 := by
  obtain ⟨a, ha, hs⟩ := leading_line
  change ((frame (by decide : 1 ≤ 2))ᵀ * psi * frame (by decide : 1 ≤ 2)).trace = _
  rw [trace_at_line, ha]
  change a ^ 2 + a ^ 2 + a * a = _
  nlinarith

private theorem last_mass : mass 2 = 2 := by
  let U := frame (le_refl 2)
  have hu : Uᵀ * U = 1 := (weightedHermitian x x corr_symm).leadingFrame_orthonormal _
  change (Uᵀ * psi * U).trace = 2
  rw [trace_mul_cycle, mul_eq_one_comm.mp hu, Matrix.one_mul, total_mass]

private theorem empty_mass : mass 0 = 0 := by simp [mass, Matrix.trace]

private theorem least_count {t : ℝ} (ht : t < 1) :
    IsLeast {i : Fin 3 | t * 2 < mass i} (componentCount x x corr_symm t) := by
  have h := componentCount_isLeast x x corr_symm ht (by rw [total_mass]; norm_num)
  change IsLeast {i : Fin 3 | t * psi.trace < mass i} _ at h
  rwa [total_mass] at h

-- The leading line explains 3/4. A lower cutoff retains it; exactly 3/4 must include the
-- second component as well because the comparison is strict.
private theorem count_seventy : componentCount x x corr_symm (7/10) = 1 := by
  apply (least_count (t := 7/10) (by norm_num)).unique
  refine ⟨by change 7/10 * 2 < mass 1; rw [first_mass]; norm_num, ?_⟩
  intro i hi
  change 7/10 * 2 < mass i at hi
  fin_cases i <;> norm_num [empty_mass, first_mass, last_mass] at *

example : componentCount x x corr_symm (3/4) = 2 := by
  apply (least_count (t := 3/4) (by norm_num)).unique
  refine ⟨by change 3/4 * 2 < mass 2; rw [last_mass]; norm_num, ?_⟩
  intro i hi
  change 3/4 * 2 < mass i at hi
  fin_cases i <;> norm_num [empty_mass, first_mass, last_mass] at *

-- Feed the *selected* dimension to the estimator. Both possible signs of the leading
-- eigenvector give the same slope; using the other eigendirection would give -3 instead.
example : pcIVW x ![2, -1] x corr_symm
    (Nat.le_of_lt_succ (componentCount x x corr_symm (7/10)).isLt) = 1/3 := by
  have h (n : Fin 3) (hn : n = 1) :
      pcIVW x ![2, -1] x corr_symm (Nat.le_of_lt_succ n.isLt) = 1/3 := by
    subst n
    obtain ⟨a, ha, hs⟩ := leading_line
    rw [pcIVW_eq_compressed]
    change correlatedIVW ((frame (by decide : 1 ≤ 2))ᵀ *ᵥ x)
      ((frame (by decide : 1 ≤ 2))ᵀ *ᵥ ![2, -1])
      ((frame (by decide : 1 ≤ 2))ᵀ * outcomeCov x corr * frame (by decide : 1 ≤ 2)) = _
    rw [ha]
    have hc : (!![a; a]ᵀ * outcomeCov x corr * !![a; a]) = !![7/2] := by
      ext i j
      fin_cases i; fin_cases j
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, outcomeCov, x, corr]
      nlinarith
    rw [hc]
    norm_num [correlatedIVW, Matrix.inv_subsingleton, Ring.inverse_eq_inv, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, x]
    apply (div_eq_iff ?_).mpr
    · nlinarith
    · intro heq
      nlinarith
  exact h _ count_seventy
