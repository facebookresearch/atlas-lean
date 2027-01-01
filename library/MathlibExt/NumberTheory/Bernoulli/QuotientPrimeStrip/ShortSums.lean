/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ProductRanges
import Mathlib.Algebra.BigOperators.Module

/-!
# One short factor

On a strip in `(X,X L²]` assume `2 ≤ L ≤ R`, `42 ≤ R`, `R^66 ≤ X`,
and `1 ≤ h ≤ R`. For fixed `1 ≤ d ≤ R²`, use the reciprocal estimate
with parameter `R^4` on each prefix of `[1,N]` in the second variable.
Summation by parts then permits a bounded monotone weight.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

variable {X L h : ℝ} {s : Finset ℕ} {N R : ℕ}

/-- For a finite sum supported up to `N`, a nonnegative bound on all prefix sums
persists with a factor `2 L` after multiplication by a monotone or
antitone weight with both endpoint values in `[0,L]`. This is
`Finset.sum_Ico_by_parts` with a bound on the total variation. -/
theorem weighted_sum (hs : ∀ t ∈ s, t ≤ N) {w : ℕ → ℝ}
    (hw : Monotone w ∨ Antitone w) (hw₀ : w 0 ∈ Set.Icc 0 L) (hwN : w N ∈ Set.Icc 0 L)
    {f : ℕ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ m : ℕ, ‖∑ t ∈ s.filter (· < m), f t‖ ≤ B) :
    ‖∑ t ∈ s, (w t : ℂ) * f t‖ ≤ 2 * L * B := by
  let g (t : ℕ) := if t ∈ s then f t else 0
  have hg (m : ℕ) : ‖∑ t ∈ range m, g t‖ ≤ B := by
    have he : (range m).filter (· ∈ s) = s.filter (· < m) := by
      ext
      simp [and_comm]
    unfold g
    rw [← sum_filter, he]
    exact hf m
  have e : ∑ t ∈ s, (w t : ℂ) * f t = ∑ t ∈ Ico 0 (N + 1), w t • g t := by
    have he : (Ico 0 (N + 1)).filter (· ∈ s) = s := by
      ext t
      simp only [mem_filter, mem_Ico, Nat.zero_le, true_and]
      exact and_iff_right_of_imp fun ht => Nat.lt_succ_of_le (hs _ ht)
    simp only [g, Complex.real_smul, mul_ite, mul_zero, ← sum_filter, he]
  have hv : ∑ t ∈ range N, |w (t + 1) - w t| ≤ L := by
    rcases hw with hm | hm
    · simp_rw [abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ _)))]
      rw [sum_range_sub]
      linarith [hw₀.1, hwN.2]
    · simp_rw [abs_of_nonpos (sub_nonpos.mpr (hm (Nat.le_succ _)))]
      rw [sum_neg_distrib, sum_range_sub]
      linarith [hw₀.2, hwN.1]
  rw [e, sum_Ico_by_parts w g (Nat.zero_lt_succ N), sum_range_zero, smul_zero, sub_zero,
    Nat.succ_sub_one, ← range_eq_Ico]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hwN.1, two_mul, add_mul]
  refine add_le_add (mul_le_mul hwN.2 (hg _) (norm_nonneg _) (hw₀.1.trans hw₀.2)) ?_
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hv hb))
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)

private lemma fixed_factor (hs : Strip X L s) (hl : 2 ≤ L)
    (hlr : L ≤ R) (hr : 42 ≤ (R : ℝ)) (hx : (R : ℝ) ^ 66 ≤ X)
    (hh : 1 ≤ h) (hh' : h ≤ R) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ R ^ 2)
    (m : ℕ) :
    ‖∑ t ∈ (Icc 1 N).filter (· < m), twist s X h (d * t)‖ ≤ X / (R : ℝ) ^ 4 := by
  have hR : 1 ≤ (R : ℝ) := by linarith
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd₂ : (d : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hd'
  have hd₀ : 0 < (d : ℝ) := by linarith
  have hl₀ : 0 < L := by linarith
  have hx₀ : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hr₄ : (R : ℝ) ≤ (R : ℝ) ^ 4 := le_self_pow₀ hR (by decide)
  let u := ((Icc 1 N).filter (· < m)).filter (fun t => d * t ∈ s)
  have hu : Set.OrdConnected (u : Set ℕ) := by
    refine ⟨?_⟩
    intro a ha b hb t ht
    simp only [u, mem_coe, mem_filter, mem_Icc] at ha hb ⊢
    exact ⟨⟨⟨ha.1.1.1.trans ht.1, ht.2.trans hb.1.1.2⟩, ht.2.trans_lt hb.1.2⟩,
      hs.interval.out ha.2 hb.2 ⟨Nat.mul_le_mul_left _ ht.1, Nat.mul_le_mul_left _ ht.2⟩⟩
  have ht (t : ℕ) (hm : t ∈ u) :
      X / d ≤ 2 * t ∧ (t : ℝ) ≤ X / d * ((R : ℝ) ^ 4) ^ 2 := by
    have H := hs.bounds _ (mem_filter.mp hm).2
    rw [Nat.cast_mul] at H
    constructor
    · rw [div_le_iff₀ hd₀]
      linarith [H.1, mul_nonneg hd₀.le (Nat.cast_nonneg (α := ℝ) t)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hd₀, mul_comm]
    exact H.2.trans (by gcongr; exact hlr.trans hr₄)
  have hZ : ((R : ℝ) ^ 4) ^ 16 ≤ X / d := by
    rw [le_div_iff₀ hd₀, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left hd₂ (by positivity)).trans (by rw [← pow_add]; exact hx)
  have hC : (X / d) ^ 2 ≤ 4 * (h * X ^ 2 / d) := by
    rw [div_pow]
    calc
      _ ≤ 1 * X ^ 2 / d := by rw [one_mul]; gcongr; nlinarith
      _ ≤ h * X ^ 2 / d := by gcongr
      _ ≤ _ := by have : 0 < h := by linarith
                  exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hC' : h * X ^ 2 / d ≤ ((R : ℝ) ^ 4) ^ 2 * (X / d) ^ 2 := by
    calc
      _ = h * d * (X / d) ^ 2 := by field_simp
      _ ≤ (R : ℝ) ^ 4 * (R : ℝ) ^ 4 * (X / d) ^ 2 := by
        have := hd₂.trans (pow_le_pow_right₀ hR (by decide : 2 ≤ 4))
        have := hh'.trans hr₄
        have : 0 ≤ h := by linarith
        gcongr
      _ = _ := by ring
  have H := reciprocal_interval hu (hr.trans hr₄) hZ ht hC hC'
  unfold twist
  simp only [← sum_filter, Nat.cast_mul, ← div_div]
  refine H.trans ?_
  gcongr
  exact div_le_self hx₀.le hd₁


/-- On a strip in `(X,X L²]`, suppose `2 ≤ L ≤ R`, `42 ≤ R`,
`R^66 ≤ X` and `1 ≤ h ≤ R`. Let the first weight have absolute value
at most `L` on `[1,N]` and vanish above `R²`. A monotone second
weight taking values in `[0,L]` from zero through `N` gives a
product sum of norm at most `2 L² X / R²`. -/
theorem short_products (hs : Strip X L s) (hl : 2 ≤ L)
    (hlr : L ≤ R) (hr : 42 ≤ (R : ℝ)) (hx : (R : ℝ) ^ 66 ≤ X)
    (hh : 1 ≤ h) (hh' : h ≤ R)
    {A B : ℕ → ℝ} (ha : ∀ d ∈ Icc 1 N, |A d| ≤ L) (hz : ∀ d > R ^ 2, A d = 0)
    (hb : Monotone B) (hb₀ : 0 ≤ B 0) (hbN : B N ≤ L) :
    ‖productSum s X h N A B‖ ≤ 2 * L ^ 2 * X / R ^ 2 := by
  have hl₀ : 0 < L := by linarith
  have hr₀ : 0 < (R : ℝ) := by linarith
  have hx₀ : 0 < X := lt_of_lt_of_le (by positivity) hx
  let v := Icc 1 (min N (R ^ 2))
  have hv : v ⊆ Icc 1 N := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hv' : (v.card : ℝ) ≤ (R : ℝ) ^ 2 := by
    simp only [v, Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast min_le_right N (R ^ 2)
  have hB := hb (Nat.zero_le N)
  unfold productSum
  rw [← sum_subset hv (by
    intro d hd hnot
    have h₁ := mem_Icc.mp hd
    have h₂ : R ^ 2 < d := lt_of_not_ge fun he =>
      hnot (mem_Icc.mpr ⟨h₁.1, le_min h₁.2 he⟩)
    simp [hz d h₂])]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ v, L * (2 * L * (X / (R : ℝ) ^ 4)) := by
      refine sum_le_sum fun d hd => ?_
      rw [← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul (ha _ (hv hd)) ?_ (norm_nonneg _) hl₀.le
      have hd' := mem_Icc.mp hd
      exact weighted_sum (N := N) (fun _ ht => (mem_Icc.mp ht).2) (Or.inl hb)
        ⟨hb₀, hB.trans hbN⟩ ⟨hb₀.trans hB, hbN⟩ (by positivity)
        (fixed_factor hs hl hlr hr hx hh hh' hd'.1 (le_trans hd'.2 (min_le_right _ _)))
    _ = (v.card : ℝ) * (L * (2 * L * (X / (R : ℝ) ^ 4))) := by simp
    _ ≤ (R : ℝ) ^ 2 * (L * (2 * L * (X / (R : ℝ) ^ 4))) := by gcongr
    _ = _ := by field_simp

end MathlibExt.NumberTheory.QuotientPrimeStrip
