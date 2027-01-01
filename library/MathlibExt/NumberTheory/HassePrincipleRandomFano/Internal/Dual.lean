/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PairFibre

/-!
# Dual vectors of pairs of vectors and their Gram determinants
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset

variable {d n : ℕ}

section Dual

variable (a b : Sp d n)

/-- Gram determinant of two vectors. -/
noncomputable def G2 : ℝ := ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2

/-- First dual vector when `G2 a b ≠ 0`, and zero otherwise. -/
noncomputable def dual1 : Sp d n := (G2 a b)⁻¹ • (‖b‖ ^ 2 • a - inner ℝ a b • b)

/-- Second dual vector when `G2 a b ≠ 0`, and zero otherwise. -/
noncomputable def dual2 : Sp d n := (G2 a b)⁻¹ • (‖a‖ ^ 2 • b - inner ℝ a b • a)

variable {a b}

/-- If `G2 a b ≠ 0`, the inner product of `dual1 a b` with `a` is one. -/
lemma inner_dual1_a (h : G2 a b ≠ 0) : inner ℝ (dual1 a b) a = 1 := by
  simp only [dual1, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm a b, RCLike.conj_to_real]
  field_simp [h]; simp only [G2]; ring

private lemma inner_dual1_b : inner ℝ (dual1 a b) b = 0 := by
  simp only [dual1, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  ring

private lemma inner_dual2_a : inner ℝ (dual2 a b) a = 0 := by
  simp only [dual2, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm a b, RCLike.conj_to_real]
  ring

/-- If `G2 a b ≠ 0`, the inner product of `dual2 a b` with `b` is one. -/
lemma inner_dual2_b (h : G2 a b ≠ 0) : inner ℝ (dual2 a b) b = 1 := by
  simp only [dual2, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  field_simp [h]; simp only [G2]

private lemma G2_nonneg : 0 ≤ G2 a b := by
  have := abs_real_inner_le_norm a b
  have h2 : inner ℝ a b ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  unfold G2; nlinarith [h2]

/-- If `G2 a b ≠ 0`, the squared norm of `dual1 a b` is `‖b‖² / G2 a b`. -/
lemma norm_dual1_sq (h : G2 a b ≠ 0) : ‖dual1 a b‖ ^ 2 = ‖b‖ ^ 2 / G2 a b := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [dual1, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm a b, RCLike.conj_to_real]
  field_simp [h]; simp only [G2]; ring

/-- If `G2 a b ≠ 0`, the squared norm of `dual2 a b` is `‖a‖² / G2 a b`. -/
lemma norm_dual2_sq (h : G2 a b ≠ 0) : ‖dual2 a b‖ ^ 2 = ‖a‖ ^ 2 / G2 a b := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [dual2, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm a b, RCLike.conj_to_real]
  field_simp [h]; simp only [G2]; ring

/-- A vector orthogonal to `a` and `b` is orthogonal to their dual combinations. -/
private lemma inner_comb_eq_zero {k : Sp d n} (ha : inner ℝ k a = 0) (hb : inner ℝ k b = 0)
    (s t : ℝ) :
    inner ℝ k (s • dual1 a b + t • dual2 a b) = 0 := by
  simp [dual1, dual2, inner_add_right, inner_smul_right, inner_sub_right, ha, hb]

end Dual

/-- If the two monomial vectors have nonzero Gram determinant, their dual combination with real
coefficients `s,t` realises the values `s,t`. -/
lemma vals_comb (x y : Fin (n + 1) → ℤ) (h : G2 (toE (nu (d := d) x)) (toE (nu (d := d) y)) ≠ 0)
    (s t : ℝ) : vals (d := d) x y (s • dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y)) +
      t • dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))) = ![s, t] := by
  ext i; fin_cases i <;>
  simp [vals, inner_add_left, inner_smul_left, inner_dual1_a h, inner_dual1_b,
    inner_dual2_a, inner_dual2_b h]

/-- If the two monomial vectors have nonzero Gram determinant, their dual combination with
coefficients `s,t` has norm at most that of any vector realising `s,t`. -/
lemma norm_comb_le_of_vals (x y : Fin (n + 1) → ℤ)
    (h : G2 (toE (nu (d := d) x)) (toE (nu (d := d) y)) ≠ 0) (s t : ℝ) (v : Sp d n)
    (hv : vals (d := d) x y v = ![s, t]) :
    ‖s • dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y)) +
      t • dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ ≤ ‖v‖ := by
  set u := s • dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y)) +
      t • dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))
  have hk0 : inner ℝ (v - u) (toE (nu (d := d) x)) = 0 := by
    have h1 := congrFun hv 0
    have h2 := congrFun (vals_comb x y h s t) 0
    simp only [vals, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero] at h1 h2
    rw [inner_sub_left, h1, h2, sub_self]
  have hk1 : inner ℝ (v - u) (toE (nu (d := d) y)) = 0 := by
    have h1 := congrFun hv 1
    have h2 := congrFun (vals_comb x y h s t) 1
    simp only [vals, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1 h2
    rw [inner_sub_left, h1, h2, sub_self]
  have horth : inner ℝ (v - u) u = 0 := inner_comb_eq_zero hk0 hk1 s t
  have : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖v - u‖ ^ 2 := by
    rw [show v = u + (v - u) by abel, norm_add_sq_real, real_inner_comm, horth]
    simp
  nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg ‖v - u‖]

/-- Surjectivity of the real evaluation pair implies a nonzero Gram determinant of the two monomial
vectors. -/
lemma G2_ne_zero_of_surjective {x y : Fin (n + 1) → ℤ}
    (hs : Function.Surjective (vals (d := d) x y)) :
    G2 (toE (nu (d := d) x)) (toE (nu (d := d) y)) ≠ 0 := by
  set a := toE (nu (d := d) x)
  set b := toE (nu (d := d) y)
  intro h0
  set w := ‖b‖ ^ 2 • a - inner ℝ a b • b
  have hw : ‖w‖ ^ 2 = ‖b‖ ^ 2 * G2 a b := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm a b, RCLike.conj_to_real, G2]
    ring
  rw [h0, mul_zero] at hw
  have hw0 : w = 0 := by
    have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
    exact norm_eq_zero.mp this
  obtain ⟨u, hu⟩ := hs ![1, 0]
  have hua : inner ℝ u a = 1 := by
    have := congrFun hu 0; simpa [vals] using this
  have hub : inner ℝ u b = 0 := by
    have := congrFun hu 1; simpa [vals] using this
  have : inner ℝ u w = ‖b‖ ^ 2 := by
    simp only [w, inner_sub_right, inner_smul_right, hua, hub]; ring
  rw [hw0, inner_zero_right] at this
  have hb : b = 0 := by
    have : ‖b‖ = 0 := by nlinarith [norm_nonneg b]
    exact norm_eq_zero.mp this
  obtain ⟨u', hu'⟩ := hs ![0, 1]
  have : inner ℝ u' b = 1 := congrFun hu' 1
  rw [hb, inner_zero_right] at this
  exact zero_ne_one this

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
