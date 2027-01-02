/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.AlternatingValence.LocalProduct
import Mathlib.Tactic

/-!
# Distortion of the density by the remaining product

An analytic multiplier close to one has a multiplicative effect close to one on the
principal term. The contribution of its derivative is bounded separately.
-/

noncomputable section
namespace AlternatingValence

open Filter Topology

private lemma ratio_bound {u v a b : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : u ≤ 1 + 1 / 10 ^ 6) (hk' : 1 ≤ (1 + 1 / 10 ^ 6) * u) :
    (u * a + b * u * v) / (1 + (u * v) ^ 2) ≤ (1 + 1 / 10 ^ 6) * (a / (1 + v ^ 2)) + b := by
  have h : u * (1 + v ^ 2) ≤ (1 + 1 / 10 ^ 6) * (1 + (u * v) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hk' (show 0 ≤ u * v ^ 2 by positivity)]
  rw [add_div]
  refine add_le_add ?_ ?_
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h ha]
  · rw [div_le_iff₀ (by positivity)]
    have hv : u * v ≤ 1 + (u * v) ^ 2 := by nlinarith [sq_nonneg (u * v - 1)]
    linarith [mul_le_mul_of_nonneg_left hv hb]

private lemma quotient_speed (u v a : ℂ) (hv : v ≠ 0) :
    ‖a / v ^ 2‖ / (1 + ‖u / v‖ ^ 2) = ‖a‖ / (‖v‖ ^ 2 + ‖u‖ ^ 2) := by
  rw [norm_div, norm_pow, norm_div, div_pow]
  have hp := norm_pos_iff.mpr hv
  field_simp

variable {z : ℂ} {j : ℕ}

private lemma piece_speed (h₁ : power j (degree j) z ≠ 0) (h₂ : power j (degree j) z - 1 ≠ 0) :
    DifferentiableAt ℂ (piece j) z ∧
      ‖deriv (piece j) z‖ / (1 + ‖piece j z‖ ^ 2) = speed j (degree j) z := by
  let p := power j (degree j)
  have hp := (power_analytic j (degree j) z).differentiableAt.hasDerivAt
  by_cases h : j % 2 = 0
  · have he : piece j = fun w => p w / (p w - 1) := by ext1; simp [piece, p, h]
    have hd := hp.div (hp.sub_const 1) h₂
    have hd' : HasDerivAt (piece j) (-deriv p z / (p z - 1) ^ 2) z := by
      rw [he]
      convert hd using 1
      change -deriv p z / (p z - 1) ^ 2 = (deriv p z * (p z - 1) - p z * deriv p z) / _
      ring
    refine ⟨hd'.differentiableAt, ?_⟩
    rw [hd'.deriv, he, quotient_speed _ _ _ h₂, norm_neg, add_comm (‖p z - 1‖ ^ 2)]
    rfl
  have he : piece j = fun w => (p w - 1) / p w := by ext1; simp [piece, p, h]
  have hd := (hp.sub_const 1).div hp h₁
  have hd' : HasDerivAt (piece j) (deriv p z / (p z) ^ 2) z := by
    rw [he]
    convert hd using 1
    change deriv p z / (p z) ^ 2 = (deriv p z * p z - (p z - 1) * deriv p z) / _
    ring
  refine ⟨hd'.differentiableAt, ?_⟩
  rw [hd'.deriv, he, quotient_speed _ _ _ h₁]
  rfl

private lemma rotated_speed (hd : DifferentiableAt ℂ spiral z) (hne : spiral z + 1 ≠ 0) :
    ‖deriv witness z‖ / (1 + ‖witness z‖ ^ 2) = ‖deriv spiral z‖ / (1 + ‖spiral z‖ ^ 2) := by
  have h := hd.hasDerivAt
  have he : HasDerivAt witness (2 * deriv spiral z / (spiral z + 1) ^ 2) z := by
    convert (h.sub_const 1).div (h.add_const 1) hne using 1
    · rfl
    ring
  have hs : ‖spiral z + 1‖ ^ 2 + ‖spiral z - 1‖ ^ 2 = 2 * (1 + ‖spiral z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub,
      Complex.normSq_one]
    ring
  rw [he.deriv, witness, quotient_speed _ _ _ hne, hs, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma energy_bound {a b e : ℝ} (ha : 0 ≤ a)
    (h : a ≤ (1 + 1 / 10 ^ 6) * b + e) :
    a ^ 2 ≤ (1 + 1 / 20000) * b ^ 2 + 10 ^ 6 * e ^ 2 := by
  have h' : a ^ 2 ≤ ((1 + 1 / 10 ^ 6) * b + e) ^ 2 := by gcongr
  linarith [sq_nonneg (b - 25000 * e), sq_nonneg b, sq_nonneg e]

/-- At a point `z` where `spiral z ≠ -1`, the power of ring `j` avoids zero and one,
and all other enlarged disks miss `z`, the witness density is at most the squared speed
of ring `j` times `1 + 1/20000` plus `10¹⁵ / (1 + ‖z‖)²`. -/
public lemma density_bound (h : ∀ k ≠ j, ¬near k z) (hne : spiral z + 1 ≠ 0)
    (h₁ : power j (degree j) z ≠ 0) (h₂ : power j (degree j) z - 1 ≠ 0) :
    ‖deriv witness z‖ ^ 2 / (1 + ‖witness z‖ ^ 2) ^ 2 ≤
      (1 + 1 / 20000) * speed j (degree j) z ^ 2 + 10 ^ 15 / (1 + ‖z‖) ^ 2 := by
  obtain ⟨g, hg, hc, hd, he⟩ := split_spiral h
  obtain ⟨hf, hs⟩ := piece_speed h₁ h₂
  have hu := abs_norm_sub_norm_le (g z) 1
  rw [norm_one, abs_le] at hu
  have hu' : 0 < ‖g z‖ := by linarith [hu.1]
  have hb : 0 ≤ 20000 / (1 + ‖z‖) := by positivity
  have hd' : ‖deriv g z‖ ≤ 20000 / (1 + ‖z‖) * ‖g z‖ := by
    apply hd.trans
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith [hu.1]
  have hp := (hg.differentiableAt.hasDerivAt.mul hf.hasDerivAt).congr_of_eventuallyEq he
  have hh := norm_add_le (deriv g z * piece j z) (g z * deriv (piece j) z)
  rw [norm_mul, norm_mul] at hh
  have hk := ratio_bound (v := ‖piece j z‖) hu' (norm_nonneg (deriv (piece j) z)) hb
    (by linarith [hu.2]) (by linarith [hu.1])
  rw [← div_pow, rotated_speed hp.differentiableAt hne]
  have ha : ‖deriv spiral z‖ / (1 + ‖spiral z‖ ^ 2) ≤
      (1 + 1 / 10 ^ 6) * speed j (degree j) z + 20000 / (1 + ‖z‖) := by
    rw [hp.deriv, he.eq_of_nhds, Pi.mul_apply, norm_mul, ← hs]
    exact le_trans (div_le_div_of_nonneg_right (by
      linarith [mul_le_mul_of_nonneg_right hd' (norm_nonneg (piece j z))]) (by positivity)) hk
  apply (energy_bound (by positivity) ha).trans
  apply add_le_add le_rfl
  rw [div_pow, ← mul_div_assoc]
  gcongr
  norm_num

end AlternatingValence
