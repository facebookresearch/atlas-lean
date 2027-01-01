/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.Tactic.LinearCombination

/-!
# Auxiliary polynomials for the Lucas trace grid

Evaluate an integer array of size `K × L` as a polynomial in two complex variables.
At an integer `x` and a complex `y` with `by` integral for a nonzero integer `b`,
a value of norm less than `1/|b|^L` must vanish.

For a nonempty finite family of `N` such pairs with common `b`, assume `2N ≤ K L`
and coordinate bounds `|x| ≤ X`, `|y| ≤ Y` with `X,Y ≥ 1`. There exists a nonzero
array vanishing there with coefficients bounded by `K L |b|^L X^K Y^L`.
Conversely, vanishing on `L` distinct complex ordinates with `K` distinct complex
abscissas at each ordinate forces every coefficient to vanish.
-/

open scoped Matrix.Norms.Elementwise
open Finset

namespace MetaMathlibExt.Somer

variable {K L : ℕ}

/-- Evaluate the polynomial with integer coefficients `a(i,j)` on the monomials
`x^i y^j` for `i < K` and `j < L` at the complex pair `(x,y)`. -/
@[expose] public def evaluate (a : Fin K × Fin L → ℤ) (x y : ℂ) : ℂ :=
  ∑ i, x ^ i.1.val * y ^ i.2.val * (a i : ℂ)

private lemma clear_monomial {b : ℤ} {y : ℂ} (hy : ∃ c : ℤ, (b : ℂ) * y = c)
    (x : ℤ) (i : Fin K × Fin L) :
    ∃ c : ℤ, (b : ℂ) ^ L * ((x : ℂ) ^ i.1.val * y ^ i.2.val) = c := by
  obtain ⟨c, hc⟩ := hy
  refine ⟨b ^ (L - i.2.val) * x ^ i.1.val * c ^ i.2.val, ?_⟩
  push_cast
  rw [← hc, mul_pow]
  conv_lhs => lhs; rw [← Nat.sub_add_cancel i.2.isLt.le, pow_add]
  ring

/-- Let `a` be a `K × L` integer array and `x` an integer. If `b` is a nonzero
integer, `y` is complex, and `by = c` for some integer `c`, the value at `(x,y)` is
zero whenever its norm times `|b|^L` is strictly less than one. -/
public theorem evaluate_eq_zero_of_small (a : Fin K × Fin L → ℤ) (x : ℤ)
    {b : ℤ} (hb : b ≠ 0) {y : ℂ} (hy : ∃ c : ℤ, (b : ℂ) * y = c)
    (h : ‖(b : ℂ)‖ ^ L * ‖evaluate a x y‖ < 1) : evaluate a x y = 0 := by
  choose c hc using clear_monomial (K := K) (L := L) hy x
  have e : (b : ℂ) ^ L * evaluate a x y = ((∑ i, c i * a i : ℤ) : ℂ) := by
    simp only [evaluate, mul_sum, ← mul_assoc, hc, Int.cast_sum, Int.cast_mul]
  rw [← norm_pow, ← norm_mul, e, Complex.norm_intCast] at h
  have hz : ∑ i, c i * a i = 0 := by
    by_contra hn
    exact h.not_ge (by exact_mod_cast Int.one_le_abs hn)
  rw [hz, Int.cast_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (by exact_mod_cast hb))

private theorem small_kernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (hi : 0 < Fintype.card ι) (hk : 2 * Fintype.card ι ≤ Fintype.card κ)
    {B : ℝ} (hB : 1 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ∃ a : κ → ℤ, a ≠ 0 ∧ A.mulVec a = 0 ∧ ∀ j, ‖(a j : ℂ)‖ ≤ Fintype.card κ * B := by
  have hlt : Fintype.card ι < Fintype.card κ := by omega
  obtain ⟨a, ha, hzero, h⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hi
  refine ⟨a, ha, hzero, fun j ↦ ?_⟩
  have hi' : (Fintype.card ι : ℝ) < Fintype.card κ := by exact_mod_cast hlt
  have hk' : 2 * (Fintype.card ι : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  have hk1 : 1 ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hi.trans hlt
  rw [Complex.norm_intCast, ← Int.norm_eq_abs]
  refine (norm_le_pi_norm a j).trans (h.trans ?_)
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hk1
    (le_max_left 1 ‖A‖)) ((div_le_iff₀ (sub_pos.mpr hi')).mpr (by linarith) :
      (Fintype.card ι : ℝ) / (Fintype.card κ - (Fintype.card ι : ℝ)) ≤ 1)).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (max_le hB ((Matrix.norm_le_iff (by linarith)).mpr hA))
    (by positivity)

/-- Take a nonempty finite family of `N` pairs with integer first coordinates `xᵢ`
and complex second coordinates `yᵢ`. Suppose `b` is a nonzero integer and for each
`i` there exists an integer equal to `b yᵢ`. If `2N ≤ K L`, `X,Y ≥ 1`, `|xᵢ| ≤ X`,
and `|yᵢ| ≤ Y`, there exists a nonzero `K × L` integer array vanishing on every pair
with each coefficient bounded in norm by `K L |b|^L X^K Y^L`. -/
public theorem exists_auxiliary {ι : Type*} [Fintype ι] (x : ι → ℤ) (y : ι → ℂ)
    {b : ℤ} (hb : b ≠ 0) (hy : ∀ i, ∃ c : ℤ, (b : ℂ) * y i = c)
    (hi : 0 < Fintype.card ι) (hk : 2 * Fintype.card ι ≤ K * L)
    {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hx : ∀ i, ‖(x i : ℂ)‖ ≤ X)
    (hyn : ∀ i, ‖y i‖ ≤ Y) :
    ∃ a : Fin K × Fin L → ℤ, a ≠ 0 ∧ (∀ i, evaluate a (x i) (y i) = 0) ∧
      ∀ j, ‖(a j : ℂ)‖ ≤ (K : ℝ) * L * (‖(b : ℂ)‖ ^ L * (X ^ K * Y ^ L)) := by
  choose c hc using fun i ↦ clear_monomial (K := K) (L := L) (hy i) (x i)
  let A : Matrix ι (Fin K × Fin L) ℤ := Matrix.of c
  have hb1 : 1 ≤ ‖(b : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hb
  have hB := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := L) hb1)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := K) hX) (one_le_pow₀ (n := L) hY))
  have hA (i j) : ‖A i j‖ ≤ ‖(b : ℂ)‖ ^ L * (X ^ K * Y ^ L) := by
    change ‖c i j‖ ≤ _
    rw [Int.norm_eq_abs, ← Complex.norm_intCast, ← hc, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      ((pow_le_pow_left₀ (norm_nonneg _) (hx i) _).trans (pow_le_pow_right₀ hX j.1.isLt.le))
      ((pow_le_pow_left₀ (norm_nonneg _) (hyn i) _).trans (pow_le_pow_right₀ hY j.2.isLt.le))
      (by positivity) (by positivity)) (by positivity)
  obtain ⟨a, ha, hz, hn⟩ := small_kernel A hi (by simpa using hk) hB hA
  refine ⟨a, ha, fun i ↦ ?_, by simpa using hn⟩
  apply mul_left_cancel₀ (pow_ne_zero L (show (b : ℂ) ≠ 0 by exact_mod_cast hb))
  have h : ∑ j, c i j * a j = 0 := congrFun hz i
  rw [mul_zero, ← Int.cast_zero, ← h]
  simp only [evaluate, mul_sum, ← mul_assoc, hc, Int.cast_sum, Int.cast_mul]

/-- A `K × L` integer array is zero if its polynomial vanishes at `L` distinct
complex ordinates and, at each ordinate, at `K` distinct complex abscissas. The
abscissas may vary from row to row. -/
public theorem eq_zero_of_evaluate_eq_zero (a : Fin K × Fin L → ℤ)
    (x : Fin L → Fin K → ℂ) (y : Fin L → ℂ)
    (hx : ∀ r, Function.Injective (x r)) (hy : Function.Injective y)
    (h : ∀ r s, evaluate a (x r s) (y r) = 0) : a = 0 := by
  have hxzero (r : Fin L) : (fun k : Fin K ↦ ∑ l : Fin L, (a (k, l) : ℂ) * y r ^ l.val) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (hx r)
    intro s
    rw [← h r s, evaluate, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun l _ ↦ by ring
  funext ⟨k, l⟩
  have hrow := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (v := fun j : Fin L ↦ (a (k, j) : ℂ)) hy (fun r ↦ congrFun (hxzero r) k)
  exact Int.cast_eq_zero.mp (congrFun hrow l)

end MetaMathlibExt.Somer
