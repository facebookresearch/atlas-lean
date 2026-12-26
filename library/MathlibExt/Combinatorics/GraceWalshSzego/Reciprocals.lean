/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

/-!
# Reciprocal sums for points outside an open disc

Fix a point `x` inside the disc of radius `R` centred at zero. The affine map
`u ↦ conj x + (R² - conj x * x) * u` sends every reciprocal `(x - z)⁻¹` with
`‖z‖ ≥ R` into the closed disc of radius `R`. It also sends zero there, so a
sum with fewer than `n` terms can be padded with zeros. The triangle inequality
then separates the average from the reciprocal associated with an interior point.
-/

open scoped ComplexConjugate

namespace MathlibExt.Combinatorics.GraceWalshSzego

variable {R : ℝ} {x : ℂ}

/-- For any real radius and complex points, the difference of the squared norms
factors into the two signed squared-radius differences. -/
private lemma disc_identity (R : ℝ) (x z : ℂ) :
    ‖(R : ℂ) ^ 2 - conj x * z‖ ^ 2 - (R * ‖x - z‖) ^ 2 =
      (R ^ 2 - ‖x‖ ^ 2) * (R ^ 2 - ‖z‖ ^ 2) := by
  simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [sq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- For an interior point `x` and a point `z` on or outside the circle, the
affine image of the reciprocal difference lies in the closed disc. -/
private lemma reciprocal_bound (hx : ‖x‖ < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    ‖conj x + ((R : ℂ) ^ 2 - conj x * x) * (x - z)⁻¹‖ ≤ R := by
  have hR := (norm_nonneg x).trans hx.le
  have hne : x - z ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm (hx.trans_le hz).ne)
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hne)).mp
  rw [← Complex.norm_mul, add_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one,
    show conj x * (x - z) + ((R : ℂ) ^ 2 - conj x * x) = (R : ℂ) ^ 2 - conj x * z by ring]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
  rw [← sub_nonpos, disc_identity]
  exact mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hR).mpr hx.le))
    (sub_nonpos.mpr ((sq_le_sq₀ hR (norm_nonneg _)).mpr hz))

/-- For at most `n` exterior or boundary points and an interior `x`, the sum of
the transformed reciprocals, padded with copies of `conj x`, has norm at most `nR`. -/
private lemma sum_bound (hx : ‖x‖ < R) {n : ℕ} (roots : Multiset ℂ)
    (hd : roots.card ≤ n) (hr : ∀ z ∈ roots, R ≤ ‖z‖) :
    ‖(n : ℂ) * conj x +
      ((R : ℂ) ^ 2 - conj x * x) * (roots.map fun z => (x - z)⁻¹).sum‖ ≤ n * R := by
  induction roots using Multiset.induction_on generalizing n with
  | empty =>
    rw [Multiset.map_zero, Multiset.sum_zero, mul_zero, add_zero, Complex.norm_mul,
      Complex.norm_natCast, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hx.le n.cast_nonneg
  | cons z roots ih =>
    rw [Multiset.card_cons] at hd
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ hd).elim
    | succ n =>
      have hz := reciprocal_bound hx (hr z (Multiset.mem_cons_self _ _))
      have hrest := ih (Nat.le_of_succ_le_succ hd) fun y hy =>
        hr y (Multiset.mem_cons_of_mem hy)
      rw [Multiset.map_cons, Multiset.sum_cons, Nat.cast_succ, Nat.cast_succ]
      calc
        _ = ‖(conj x + ((R : ℂ) ^ 2 - conj x * x) * (x - z)⁻¹) +
              ((n : ℂ) * conj x +
                ((R : ℂ) ^ 2 - conj x * x) * (roots.map fun y => (x - y)⁻¹).sum)‖ := by
          congr 1
          ring
        _ ≤ R + n * R := (norm_add_le _ _).trans (add_le_add hz hrest)
        _ = _ := by ring

/-- For `n > 0` and `x,w` in the open disc of radius `R` centred at zero, a multiset
of at most `n` roots on or outside the circle cannot cancel the constant term `n`
in the reciprocal sum below. Roots are counted with multiplicity. -/
public lemma reciprocal_sum_ne {n : ℕ} {R : ℝ} {x w : ℂ} (hn : 0 < n)
    (hx : ‖x‖ < R) (hw : ‖w‖ < R) (roots : Multiset ℂ) (hd : roots.card ≤ n)
    (hr : ∀ z ∈ roots, R ≤ ‖z‖) :
    (n : ℂ) + (w - x) * (roots.map fun z => (x - z)⁻¹).sum ≠ 0 := by
  have hR := (norm_nonneg x).trans hx.le
  have hout : R * ‖x - w‖ < ‖(R : ℂ) ^ 2 - conj x * w‖ := by
    apply (sq_lt_sq₀ (mul_nonneg hR (norm_nonneg _)) (norm_nonneg _)).mp
    rw [← sub_pos, disc_identity]
    exact mul_pos (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hR).mpr hx))
      (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hR).mpr hw))
  intro h
  let S := (roots.map fun z => (x - z)⁻¹).sum
  have he : (x - w) * S = (n : ℂ) := by
    rw [← neg_sub w x, neg_mul]
    exact (eq_neg_of_add_eq_zero_left h).symm
  let A := (n : ℂ) * conj x + ((R : ℂ) ^ 2 - conj x * x) * S
  have hA : (x - w) * A = (n : ℂ) * ((R : ℂ) ^ 2 - conj x * w) := by
    calc
      _ = (x - w) * n * conj x + ((R : ℂ) ^ 2 - conj x * x) * ((x - w) * S) := by
        unfold A
        ring
      _ = _ := by rw [he]; ring
  have heq := congrArg (‖·‖) hA
  rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_natCast] at heq
  apply (mul_lt_mul_of_pos_left hout (Nat.cast_pos.mpr hn)).not_ge
  calc
    _ = ‖x - w‖ * ‖A‖ := heq.symm
    _ ≤ ‖x - w‖ * (n * R) :=
      mul_le_mul_of_nonneg_left (sum_bound hx roots hd hr) (norm_nonneg _)
    _ = _ := by ring

end MathlibExt.Combinatorics.GraceWalshSzego
