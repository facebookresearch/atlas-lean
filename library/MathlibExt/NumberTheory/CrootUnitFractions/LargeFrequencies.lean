/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.CenteredWindow
public import MathlibExt.NumberTheory.CrootUnitFractions.FrequencyBounds
public import MathlibExt.NumberTheory.CrootUnitFractions.PeriodBounds

/-!
# Fourier decay from missed denominators

For `n ≤ B^145`, missing the frequency window of diameter `B^105` gives a cosine deficit
of order `B^(-80)`. At least `B^111` such factors give the uniform exponential saving
`exp (-B^31/2)`.
-/

open Finset Real

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem missed_cos_bound {B n : ℕ} {h : ℤ} (hB : 0 < B) (hn : 0 < n) (hle : n ≤ B ^ 145)
    (hm : ¬∃ w ∈ centeredWindow h (B ^ 105), (n : ℤ) ∣ w) :
    |cos (π * (h : ℝ) / n)| ≤ exp (-(1 / (2 * (B : ℝ) ^ 80))) := by
  let t := (h : ℝ) / n
  let z := |t - round t|
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hz : 0 ≤ z := abs_nonneg _
  have hl : (B : ℝ) ^ 105 ≤ (2 * B ^ 40 * z) * B ^ 105 := by
    calc
      _ ≤ 2 * n * z := by simpa only [Nat.cast_pow] using (centeredWindow_gap hn hm).le
      _ ≤ 2 * (B : ℝ) ^ 145 * z := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num)) hz
      _ = _ := by ring
  have hd : 1 / (2 * (B : ℝ) ^ 40) ≤ z := by
    rw [div_le_iff₀ (by positivity), mul_comm z]
    apply le_of_mul_le_mul_right _ (pow_pos hb 105)
    simpa only [one_mul] using hl
  rw [mul_div_assoc]
  apply (abs_cos_pi_mul_le_exp t).trans (exp_le_exp.mpr ?_)
  change -(2 * z ^ 2) ≤ _
  have hs := pow_le_pow_left₀ (by positivity) hd 2
  have he : 1 / (2 * (B : ℝ) ^ 80) = 2 * (1 / (2 * (B : ℝ) ^ 40)) ^ 2 := by
    field_simp
  rw [he]
  linarith

/-- For admissible denominators, at any integer frequency whose window misses at least
`B^111` denominators, the norm of the generating product is at most `2^|D| * exp (-B^31/2)`,
provided `B > 0`. -/
public theorem norm_exponentialProduct_le_of_missed {B : ℕ} {D : Finset ℕ} {h : ℤ} (hB : 0 < B)
    (hD : ∀ n ∈ D, AdmissibleDenominator B n)
    (hm : B ^ 111 ≤ (missed D (centeredWindow h (B ^ 105))).card) :
    ‖exponentialProduct D h‖ ≤ 2 ^ D.card * exp (-((B : ℝ) ^ 31 / 2)) := by
  let J := missed D (centeredWindow h (B ^ 105))
  let f (n : ℕ) := |cos (π * (h : ℝ) / n)|
  let δ := 1 / (2 * (B : ℝ) ^ 80)
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hJ : J ⊆ D := filter_subset _ _
  have hrest : (∏ n ∈ D \ J, f n) ≤ 1 :=
    prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_cos_le_one _)
  have hsub : (∏ n ∈ D, f n) ≤ ∏ n ∈ J, f n := by
    rw [← prod_sdiff hJ]
    exact (mul_le_mul_of_nonneg_right hrest (prod_nonneg (fun _ _ ↦ abs_nonneg _))).trans_eq
      (one_mul _)
  have hprod : (∏ n ∈ J, f n) ≤ (exp (-δ)) ^ J.card := by
    rw [← prod_const (s := J)]
    refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun n hn ↦ ?_
    exact missed_cos_bound hB (Nat.pos_of_ne_zero (hD n (hJ hn)).1.ne_zero) (hD n (hJ hn)).2.2.1
      (mem_filter.mp hn).2
  have hc : (B : ℝ) ^ 111 ≤ J.card := by exact_mod_cast hm
  have hrate : (B : ℝ) ^ 31 / 2 ≤ J.card * δ := by
    dsimp only [δ]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact (show (B : ℝ) ^ 31 / 2 * (2 * B ^ 80) = B ^ 111 by ring).le.trans hc
  rw [norm_exponentialProduct]
  refine mul_le_mul_of_nonneg_left (hsub.trans (hprod.trans ?_)) (by positivity)
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith)

end MathlibExt.NumberTheory.CrootUnitFractions
