/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SpectralIntervalProjection
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Both clipping endpoints, skew error, and a singleton interval

A rotated two-dimensional matrix has symmetric-part eigenvalues $-9,16$. Clipping to
$[0,1]$ gives a nondiagonal projection. The skew part adds eight to the squared error.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder

namespace Matrix.SpectralInterval.Examples

private abbrev I₂ := Fin 2
private abbrev M := Matrix I₂ I₂ ℝ
private def X : M := !![7, -10; -14, 0]
private noncomputable def Q : M := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
private def d : I₂ → ℝ := ![-9, 16]
private noncomputable def P : M := !![16 / 25, -12 / 25; -12 / 25, 9 / 25]
private lemma orth : Q ∈ orthogonalGroup I₂ ℝ := by
  apply (mem_orthogonalGroup_iff' I₂ ℝ).mpr
  ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
    norm_num [Q, Fin.sum_univ_two, Matrix.one_apply]

private lemma trX : Xᵀ = !![7, -14; -10, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma eig : (1 / 2 : ℝ) • (X + Xᵀ) = Q * diagonal d * Qᵀ := by
  rw [trX]
  ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
    norm_num [X, Q, d, Matrix.mul_diagonal, Fin.sum_univ_two]

private lemma clipped : Q * diagonal (fun i ↦ max 0 (min 1 (d i))) * Qᵀ = P := by
  ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, d, Matrix.mul_diagonal, Fin.sum_univ_two]

private lemma two_norm_sq (A : M) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs]

private lemma actual_dist : ‖X - P‖ ^ 2 = 314 := by
  rw [two_norm_sq]; norm_num [X, P, Fin.sum_univ_two]

example : (∀ H : M, H.IsSymm → H.PosSemidef → (1 - H).PosSemidef →
      ‖X - P‖ ≤ ‖X - H‖ ∧ (‖X - H‖ = ‖X - P‖ ↔ H = P)) ∧
    ‖X - P‖ ^ 2 = 314 ∧ ‖(1 / 2 : ℝ) • (X - Xᵀ)‖ ^ 2 = 8 ∧
    (∑ i, (Metric.infDist (d i) (Set.Icc (0 : ℝ) 1)) ^ 2) = 306 := by
  obtain ⟨B, _, nearest, formula⟩ := exists_unique_nearest_clipped X 0 1 (by norm_num)
  obtain ⟨ep, dist⟩ := formula ⟨Q, orth⟩ d eig
  have bp : B = P := ep.trans clipped
  have skew : ‖(1 / 2 : ℝ) • (X - Xᵀ)‖ ^ 2 = 8 := by
    rw [trX, two_norm_sq]; norm_num [X, Fin.sum_univ_two]
  refine ⟨?_, actual_dist, skew, ?_⟩
  · intro H hs lo hi; rw [← bp]; apply nearest H; simpa using And.intro hs ⟨lo, hi⟩
  · rw [bp, actual_dist, skew] at dist; linarith

example {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (a : ℝ) :
    ∃ B : Matrix ι ι ℝ, B = a • 1 ∧
      ∀ H : Matrix ι ι ℝ, H.IsSymm → (H - a • 1).PosSemidef → (a • 1 - H).PosSemidef →
        ‖A - B‖ ≤ ‖A - H‖ ∧ (‖A - H‖ = ‖A - B‖ ↔ H = B) := by
  obtain ⟨B, h, nearest, _⟩ := exists_unique_nearest_clipped A a a le_rfl
  exact ⟨B, le_antisymm (le_iff.mpr h.2.2) (le_iff.mpr h.2.1),
    fun H hs lo hi ↦ nearest H ⟨hs, lo, hi⟩⟩

end Matrix.SpectralInterval.Examples
