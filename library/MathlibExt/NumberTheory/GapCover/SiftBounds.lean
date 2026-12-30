/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.GapScale
public import MathlibExt.NumberTheory.GapCover.SmoothTail
public import MathlibExt.NumberTheory.GapCover.RandomResidues
import Mathlib.Tactic

/-!
# Survival and smooth integers at the chosen scales

Use the primorial unit density at both endpoints to estimate survival.
For smooth integers, tilt the reciprocal prime sum by `100 log T / T`,
where `T` is the logarithm of the truncation bound.
-/

open Finset Real Filter
open Nat.SquareInterval (density density_pos)

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

/-- Primes in the interval used to choose independent uniform residues. -/
@[expose] public def siftPrimes (R : ℕ) :=
  gapPrimes (siftStart (log R)) (siftEnd (log R))

variable {R y : ℕ} {M : ℝ}

private lemma density_ratio {u z : ℕ} (hu : u ≤ z) :
    survival (gapPrimes u z) = density z / density u := by
  rw [eq_div_iff (density_pos _).ne']
  unfold density
  exact prod_sdiff (Nat.primesLE_mono hu)

private lemma survival_estimate {T : ℝ} {u z : ℕ} (hM : 8 ≤ M) (h : LargeScale T)
    (hu : u ≤ z) (hul : log u ≤ 3 * log T)
    (hz : stretch T * log T / 1000 ≤ log z) (hz' : log z ≤ T)
    (h₁ : (density u)⁻¹ ≤ M * log u) (h₂ : log z / M ≤ (density z)⁻¹)
    (h₃ : (density z)⁻¹ ≤ M * log z) :
    1 / (M * T) ≤ survival (gapPrimes u z) ∧
    survival (gapPrimes u z) * stretch T ≤ 3000 * M ^ 2 := by
  have hM' : 0 < M := by linarith
  have hT : 0 < T := by linarith [h.two]
  have hl : 0 < log T := zero_lt_one.trans_le h.first
  have hs : 0 < stretch T := by linarith [h.length]
  have hp := density_pos z
  have hq := density_pos u
  have hq' : density u ≤ 1 := by
    unfold density
    exact (survival_bounds (S := u.primesLE)
      (fun _ hp => (Nat.mem_primesLE.mp hp).2.one_lt)).2
  rw [density_ratio hu]
  constructor
  · refine le_trans ?_ (le_div_self hp.le hq hq')
    rw [one_div, inv_le_comm₀ (by positivity) hp]
    exact h₃.trans (mul_le_mul_of_nonneg_left hz' hM'.le)
  · have hm : density z * (stretch T * log T) ≤ 1000 * M := by
      have h' := (div_le_iff₀ hM').mp h₂
      rw [inv_mul_eq_div, le_div_iff₀ hp] at h'
      linarith [mul_le_mul_of_nonneg_left hz hp.le]
    rw [div_eq_mul_inv]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_left hul hM'.le)) hp.le) hs.le) ?_
    linarith [mul_le_mul_of_nonneg_left hm hM'.le]

private lemma smooth_estimate (hR : 1 < R) (h : LargeScale (log R))
    (hp : primeExp (siftEnd (log R)) ≤ log R ^ 2)
    (hy : R ^ 100 ≤ y) (hy' : (y : ℝ) ≤ (R : ℝ) ^ 100 * log R ^ 2) :
    log R * (Nat.smoothNumbersUpTo y (siftEnd (log R) + 1)).card ≤ (R : ℝ) ^ 100 := by
  let T := log R
  have hr : 0 < R := by omega
  have ht : 0 < T := by unfold T; linarith [h.two]
  have hl : 0 < log T := zero_lt_one.trans_le h.first
  have hz : 0 < siftEnd T := by
    obtain ⟨hu, huv, -⟩ := h.endpoints hr
    exact Nat.zero_lt_one.trans_le (hu.le.trans huv)
  have h₁ : 100 * log T / T ≤ 1 / 2 := by
    rw [div_le_iff₀ ht]
    linarith [h.ratio]
  have h₂ : 2 * (100 * log T / T * log (siftEnd T)) ≤ log (log T) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h.end_bounds.2 (by positivity : 0 ≤ 100 * log T / T))
      (by norm_num : (0 : ℝ) ≤ 2)) ?_
    change 2 * (100 * log T / T * (stretch T * log T / 500)) ≤ _
    unfold stretch
    field_simp
    linarith [h.second]
  have h₃ : 50 * log T ≤ 100 * log T / T * log y := by
    have h₀ : 100 * T ≤ log y := by
      have he := log_le_log (by positivity : 0 < (R : ℝ) ^ 100)
        (by exact_mod_cast hy : (R : ℝ) ^ 100 ≤ y)
      rw [log_pow] at he
      simpa [T] using he
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    nlinarith
  have he := smooth_tail (lt_of_lt_of_le (by positivity) hy) hz (by positivity) h₁
    (by unfold T; linarith [h.two] : 1 < T) hp h₂ h₃
  refine (mul_le_mul_of_nonneg_left he ht.le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < T ^ 10)]
  refine (mul_le_mul_of_nonneg_left hy' ht.le).trans ?_
  have h₄ : T ^ 3 ≤ T ^ 10 := pow_le_pow_right₀ (by unfold T; linarith [h.two]) (by decide)
  unfold T at *
  linarith [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (R : ℝ) ^ 100)]

/-- Survival is at least `1/(M log R)` and its product with `stretch (log R)` is at most
`3000 M²`. For `y` from `R¹⁰⁰` through `R¹⁰⁰ (log R)²`, the count of positive integers up
to `y` with prime factors at most `siftEnd (log R)`, times `log R`, is at most `R¹⁰⁰`. -/
public structure SiftBounds (R : ℕ) (M : ℝ) : Prop where
  lower : 1 / (M * log R) ≤ survival (siftPrimes R)
  upper : survival (siftPrimes R) * stretch (log R) ≤ 3000 * M ^ 2
  smooth : ∀ y : ℕ, R ^ 100 ≤ y → (y : ℝ) ≤ (R : ℝ) ^ 100 * log R ^ 2 →
    log R * (Nat.smoothNumbersUpTo y (siftEnd (log R) + 1)).card ≤ (R : ℝ) ^ 100

/-- For one absolute `M ≥ 8`, the survival and smooth-count estimates of
`SiftBounds` hold for all sufficiently large natural `R`. -/
public theorem eventually_siftBounds :
    ∃ M : ℝ, 8 ≤ M ∧ ∀ᶠ R : ℕ in atTop, SiftBounds R M := by
  obtain ⟨C, hC, hc⟩ := prime_moments
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht.eventually_ge_atTop C, ht.eventually_ge_atTop N,
    ht.eventually eventually_largeScale, eventually_gt_atTop 1] with R hc' hn h hr
  change LargeScale (log R) at h
  change C ≤ log R at hc'
  change (N : ℝ) ≤ log R at hn
  obtain ⟨_, huv, hv⟩ := h.endpoints (by omega : 0 < R)
  have hu : N ≤ siftStart (log R) := by
    exact_mod_cast hn.trans ((show log R ≤ log R ^ 2 by nlinarith [h.two]).trans h.start_bounds.1)
  have h₁ := hN _ hu
  have h₂ := hN _ (hu.trans huv)
  have ht' : 0 < log R := by linarith [h.two]
  have hz : log (siftEnd (log R)) ≤ log R := h.end_bounds.2.trans (by linarith [h.mul_log_le])
  obtain ⟨ha, hb⟩ := survival_estimate hC h huv h.start_bounds.2 h.end_bounds.1 hz
    h₁.2.2 (h₂.1.trans h₂.2.1) h₂.2.2
  refine ⟨ha, hb, fun _ => smooth_estimate hr h ?_⟩
  exact h₂.2.1.trans (h₂.2.2.trans (by
    rw [sq]
    exact mul_le_mul hc' hz (log_natCast_nonneg _) ht'.le))

end

end MathlibExt.NumberTheory.GapCover
