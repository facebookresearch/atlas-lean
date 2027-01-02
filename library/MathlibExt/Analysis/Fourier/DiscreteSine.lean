/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite Dirichlet difference and the type-I discrete sine transform

The zero extension at both endpoints makes divergence the negative transpose of difference.
This gives orthogonality of distinct sine modes; a telescoping cosine sum gives their norms.
-/

@[expose] public section

noncomputable section

open Real Matrix

namespace DiscreteSine

/-- For `n` real values, extend by zero at both ends and take the `n + 1` forward differences.
With no interior sites the single difference is zero.
Sources: Dauxois, Peyrard and Ruffo, arXiv:nlin/0501053v2, §1, Eq. (1). -/
def difference {n : ℕ} (x : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) x 0 j - Fin.cons (α := fun _ ↦ ℝ) 0 x j

/-- For `n + 1` real bond values, the divergence at each of the `n` interior sites is the
right value minus the left value.
Sources: Fermi, Pasta and Ulam, LA-1940, p. 4, Eqs. (1)–(2). -/
def divergence {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin n) : ℝ := y i.succ - y i.castSucc

/-- For any real site and bond vectors (including zero sites), divergence is the negative
transpose of the difference with zero boundary values.
Sources: derived here by summation by parts from LA-1940, Eqs. (1)–(2). -/
theorem sum_mul_divergence {n : ℕ} (x : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    ∑ i, x i * divergence y i = -(∑ j, difference x j * y j) := by
  simp only [divergence, difference, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) x 0 j * y j),
    Fin.sum_univ_succ (fun j ↦ Fin.cons (α := fun _ ↦ ℝ) 0 x j * y j)]
  simp

/-- For a zero-based mode `k < n`, the phase increment between adjacent sites is `(k+1)π/(n+1)`.
Sources: Dauxois, Peyrard and Ruffo, arXiv:nlin/0501053v2, §1, preceding Eq. (2). -/
def angle {n : ℕ} (k : Fin n) : ℝ := ((k.val : ℝ) + 1) * π / (n + 1)

private lemma angle_mul {n : ℕ} (k : Fin n) : (n + 1 : ℝ) * angle k = (k.val + 1 : ℝ) * π := by
  unfold angle
  field_simp

private lemma angle_pos_lt {n : ℕ} (k : Fin n) : 0 < angle k ∧ angle k < π := by
  have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
  constructor
  · unfold angle; positivity
  · unfold angle
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    nlinarith [mul_pos (sub_pos.mpr hk) pi_pos]

/-- With zero-based indices `i,k < n`, the normalized type-I discrete sine matrix has entries
`√(2/(n+1)) sin((i+1)(k+1)π/(n+1))`. For `n = 0` it is empty.
Sources: Dauxois, Peyrard and Ruffo, arXiv:nlin/0501053v2, §1, preceding Eq. (2). -/
def matrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun k i ↦
  √(2 / (n + 1 : ℝ)) * sin (((i.val : ℝ) + 1) * angle k)

/-- The normalized sine matrix is symmetric for every finite length, including zero.
Sources: derived here from the sine coordinates in arXiv:nlin/0501053v2, §1. -/
theorem transpose_matrix (n : ℕ) : (matrix n)ᵀ = matrix n := by
  ext i j
  change _ * sin _ = _ * sin _
  congr 2
  unfold angle
  ring

private lemma difference_matrix {n : ℕ} (k : Fin n) (j : Fin (n + 1)) :
    difference (matrix n k) j = √(2 / (n + 1 : ℝ)) *
      (sin (((j.val : ℝ) + 1) * angle k) - sin ((j.val : ℝ) * angle k)) := by
  have right : Fin.snoc (α := fun _ ↦ ℝ) (matrix n k) 0 j =
      √(2 / (n + 1 : ℝ)) * sin (((j.val : ℝ) + 1) * angle k) := by
    cases j using Fin.lastCases with
    | last =>
      have hz : sin (((k.val : ℝ) + 1) * π) = 0 := by
        simpa only [Nat.cast_add_one] using sin_nat_mul_pi (k.val + 1)
      rw [Fin.snoc_last, Fin.val_last, angle_mul, hz, mul_zero]
    | cast i => simp [matrix]
  have left : Fin.cons (α := fun _ ↦ ℝ) 0 (matrix n k) j =
      √(2 / (n + 1 : ℝ)) * sin ((j.val : ℝ) * angle k) := by
    cases j using Fin.cases <;> simp [matrix]
  rw [difference, right, left, mul_sub]

/-- For every zero-based `k < n`, row `k` of the sine matrix satisfies the fixed-end
second-difference equation with eigenvalue `−(2 sin((k+1)π/(2(n+1))))²` at every site.
Sources: Dauxois, Peyrard and Ruffo, arXiv:nlin/0501053v2, §1, Eq. (2); derived here. -/
theorem divergence_difference_matrix {n : ℕ} (k i : Fin n) :
    divergence (difference (matrix n k)) i =
      -(2 * sin (((k.val : ℝ) + 1) * π / (n + 1) / 2)) ^ 2 * matrix n k i := by
  change _ = -(2 * sin (angle k / 2)) ^ 2 * matrix n k i
  simp only [divergence, difference_matrix, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, matrix]
  set a := angle k
  set b := ((i.val : ℝ) + 1) * a
  have h₁ : ((i.val : ℝ) + 1 + 1) * a = b + a := by dsimp [b]; ring
  have h₂ : (i.val : ℝ) * a = b - a := by dsimp [b]; ring
  have hd : cos a = 1 - 2 * sin (a / 2) ^ 2 := by
    have h := cos_two_mul (a / 2)
    rw [show 2 * (a / 2) = a by ring] at h
    linarith [sin_sq_add_cos_sq (a / 2)]
  rw [h₁, h₂, sin_add, sin_sub, hd]
  ring

private lemma symmetric_laplacian {n : ℕ} (x y : Fin n → ℝ) :
    ∑ i, x i * divergence (difference y) i = ∑ i, y i * divergence (difference x) i := by
  rw [sum_mul_divergence, sum_mul_divergence]
  simp_rw [mul_comm (difference x _) (difference y _)]

private lemma sine_sum {m : ℕ} (a : ℝ) :
    2 * sin a * (∑ i : Fin m, cos (2 * ((i.val : ℝ) + 1) * a)) =
      sin ((2 * m + 1) * a) - sin a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [mul_add, ih]
    set b := 2 * ((m : ℝ) + 1) * a
    have h₁ : (2 * (m : ℝ) + 1) * a = b - a := by dsimp [b]; ring
    have h₂ : (2 * ((m : ℝ) + 1) + 1) * a = b + a := by dsimp [b]; ring
    rw [h₁, h₂, sin_sub, sin_add]
    ring

private lemma norm_row {n : ℕ} (k : Fin n) : ∑ i, matrix n k i * matrix n k i = 1 := by
  let a := angle k
  have hEnd : sin ((2 * n + 1 : ℝ) * a) = -sin a := by
    have hh : (2 * n + 1 : ℝ) * a = ((k.val + 1 : ℕ) : ℝ) * (2 * π) - a := by
      push_cast
      change (2 * n + 1 : ℝ) * angle k = _ - angle k
      linear_combination 2 * angle_mul k
    rw [hh, sin_nat_mul_two_pi_sub]
  have hcos := sine_sum (m := n) a
  rw [hEnd] at hcos
  have hs := (sin_pos_of_pos_of_lt_pi (angle_pos_lt k).1 (angle_pos_lt k).2).ne'
  have hc : ∑ i : Fin n, cos (2 * ((i.val : ℝ) + 1) * a) = -1 := by
    apply mul_left_cancel₀ (show 2 * sin a ≠ 0 by exact mul_ne_zero (by norm_num) hs)
    linarith
  have hsquare (i : Fin n) : (matrix n k i * matrix n k i) =
      (1 - cos (2 * ((i.val : ℝ) + 1) * a)) / (n + 1) := by
    change (√(2 / (n + 1 : ℝ)) * sin (((i.val : ℝ) + 1) * a)) *
      (√(2 / (n + 1 : ℝ)) * sin _) = _
    rw [mul_assoc 2, cos_two_mul_eq_one_sub, mul_mul_mul_comm, ← sq,
      Real.sq_sqrt (by positivity)]
    ring
  simp_rw [hsquare]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hc]
  simp [show (n : ℝ) + 1 ≠ 0 by positivity]

private lemma orthogonal_rows {n : ℕ} (k l : Fin n) (hkl : k ≠ l) :
    ∑ i, matrix n k i * matrix n l i = 0 := by
  let w (j : Fin n) := -(2 * sin (angle j / 2)) ^ 2
  have eqn := symmetric_laplacian (matrix n k) (matrix n l)
  simp_rw [divergence_difference_matrix] at eqn
  change (∑ i, matrix n k i * (w l * matrix n l i)) =
    ∑ i, matrix n l i * (w k * matrix n k i) at eqn
  simp_rw [mul_left_comm (matrix n k _) (w l), mul_left_comm (matrix n l _) (w k),
    mul_comm (matrix n l _) (matrix n k _)] at eqn
  rw [← Finset.mul_sum, ← Finset.mul_sum] at eqn
  have hw (j : Fin n) : w j = 2 * cos (angle j) - 2 := by
    have h := cos_two_mul (angle j / 2)
    rw [show 2 * (angle j / 2) = angle j by ring] at h
    dsimp [w]
    linarith [sin_sq_add_cos_sq (angle j / 2)]
  have hwne : w l ≠ w k := by
    intro he
    rw [hw, hw] at he
    have he' : angle l = angle k := Real.injOn_cos
      ⟨(angle_pos_lt l).1.le, (angle_pos_lt l).2.le⟩
      ⟨(angle_pos_lt k).1.le, (angle_pos_lt k).2.le⟩ (by linarith)
    unfold angle at he'
    have hval : (l.val : ℝ) = k.val := by
      have hh := (div_left_inj₀ (by positivity : (n : ℝ) + 1 ≠ 0)).mp he'
      nlinarith [pi_pos, (mul_left_inj' pi_ne_zero).mp hh]
    exact hkl (Fin.ext (by exact_mod_cast hval.symm))
  exact (mul_eq_zero.mp (show (w l - w k) * (∑ i, matrix n k i * matrix n l i) = 0 by
    linear_combination eqn)).resolve_left (sub_ne_zero.mpr hwne)

/-- The type-I discrete sine transform is its own inverse for every finite length: the square
of its symmetric normalized matrix is the identity, including the empty matrix.
Sources: derived here for the coordinates in arXiv:nlin/0501053v2, §1, Eq. (2). -/
theorem matrix_mul_self (n : ℕ) : matrix n * matrix n = 1 := by
  ext k l
  simp only [Matrix.mul_apply]
  have symm (i : Fin n) : matrix n i l = matrix n l i :=
    congrFun (congrFun (transpose_matrix n) l) i
  simp_rw [symm]
  by_cases h : k = l
  · subst l; rw [norm_row, Matrix.one_apply_eq]
  · rw [orthogonal_rows k l h, Matrix.one_apply_ne h]

end DiscreteSine
