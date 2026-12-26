/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.LocalSplit.Images
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Factoring the alternating projection through two torus averages

After multiplication by `alt` on both sides, the noncentral terms in two conjugate torus
sums cancel in pairs. This gives a splitting over the localized integers themselves.
-/

open Finset

namespace LocalSplit

noncomputable section

private def a : G := ⟨!![1, 3; 1, 4], by rw [Matrix.det_fin_two]; decide⟩
private def b : G := ⟨!![0, 1; 10, 6], by rw [Matrix.det_fin_two]; decide⟩

private def sandwich (x : G) : R := alt * basisElem x * alt

private lemma twist (x : G) (j : ℕ) : sandwich (t ^ j * x * t ^ (j + 1)) = -sandwich x := by
  have hn (u v : R) : u * -v = -(u * v) := mul_neg u v
  have hm (u v : R) : -u * v = -(u * v) := neg_mul u v
  induction j with
  | zero =>
    simp only [zero_add, pow_zero, one_mul, pow_one, sandwich, map_mul, mul_assoc, t_alt, hn]
  | succ j ih =>
    rw [pow_succ' t j, pow_succ t (j + 1), mul_assoc t, ← mul_assoc, mul_assoc t]
    rw [← ih]
    simp only [sandwich, map_mul, ← mul_assoc, alt_t, hm]
    rw [mul_assoc _ (basisElem t), t_alt, hn, neg_neg]

private def term (g : G) (i : ℕ) : R := sandwich (g * d ^ i * g⁻¹)

private lemma cancel (i j k : ℕ) (h : a * d ^ i * a⁻¹ = t ^ k * (b * d ^ j * b⁻¹) * t ^ (k + 1)) :
    term a i = -term b j := by
  unfold term
  rw [h, twist]

private lemma first_five : (∑ i ∈ range 5, term a i) + (∑ i ∈ range 5, term b i) = alt + alt := by
  have hz (g : G) : term g 0 = alt := by
    rw [term, sandwich, pow_zero, mul_one, mul_inv_cancel, map_one, mul_one, alt_idem.eq]
  simp only [sum_range_succ, sum_range_zero, zero_add, hz]
  rw [cancel 1 4 2 (by decide +kernel), cancel 2 3 5 (by decide +kernel),
    cancel 3 2 0 (by decide +kernel), cancel 4 1 3 (by decide +kernel)]
  abel

private lemma repeat_five (g : G) (hg : g * d ^ 5 = t ^ 6 * g) (i : ℕ) :
    term g (5 + i) = term g i := by
  have h : alt * basisElem t ^ 6 = alt := by
    have hm (u v : R) : -u * v = -(u * v) := neg_mul u v
    simp only [pow_succ, pow_zero, ← mul_assoc, alt_t, hm, neg_neg, mul_one]
  simp only [term, sandwich, pow_add, ← mul_assoc, hg, map_mul, map_pow, h]

private def block (g : G) : R := alt * basisElem g * torus * basisElem g⁻¹ * alt

private lemma expand_block (g : G) (hg : g * d ^ 5 = t ^ 6 * g) :
    block g = (↑(unitCast 10 (by decide)).unit⁻¹ : A) •
      ((∑ i ∈ range 5, term g i) + ∑ i ∈ range 5, term g i) := by
  have h : block g = (↑(unitCast 10 (by decide)).unit⁻¹ : A) • ∑ i ∈ range 10, term g i := by
    simp only [block, torus, avg, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul,
      term, sandwich, map_mul, map_pow, mul_assoc]
  rw [h, sum_range_add (term g) 5 5]
  simp only [repeat_five g hg]

/-- The alternating projection belongs to the sum of two products through the diagonal
average in the localized group ring. -/
public theorem factor_alt : ∃ p q r s : R, p * torus * q + r * torus * s = alt := by
  let u : A := ↑(unitCast 10 (by decide)).unit⁻¹
  let v : A := ↑(unitCast 4 (by decide)).unit⁻¹
  have h : block a + block b = u • ((4 : ℕ) • alt) := by
    rw [expand_block a (by decide +kernel), expand_block b (by decide +kernel), ← smul_add,
      add_add_add_comm, first_five]
    congr 1
    abel
  refine ⟨(v * 10) • (alt * basisElem a), basisElem a⁻¹ * alt,
    (v * 10) • (alt * basisElem b), basisElem b⁻¹ * alt, ?_⟩
  have hv : v * 4 = 1 := by simp [v]
  have hu : 10 * u = 1 := by simp [u]
  rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ← smul_add,
    ← mul_assoc _ _ alt, ← mul_assoc _ _ alt]
  change (v * 10) • (block a + block b) = alt
  rw [h, smul_smul, mul_assoc, hu, mul_one, ← Nat.cast_smul_eq_nsmul A, smul_smul]
  norm_num [hv]

end

end LocalSplit
