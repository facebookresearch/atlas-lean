/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.SiftBounds
public import MathlibExt.NumberTheory.GapCover.RandomCover
import MathlibExt.NumberTheory.EgyptianLeastStart.UniformLift
import MathlibExt.NumberTheory.GapCover.JointSurvival
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Uniform control of the two probabilistic errors

For fixed `k` and large `R`, control collisions uniformly at lengths from 1
through `R²⁰⁰`. Under `SiftBounds` with a fixed positive constant and lengths at
least `R¹⁰⁰`, the exceptional neighborhoods are small compared with the square
of the independent tuple survival probability.
-/

open Finset Real Filter

namespace MathlibExt.NumberTheory.GapCover

variable {k R y : ℕ} {ε M : ℝ}

private lemma large_siftStart : Tendsto (fun R : ℕ => siftStart (log R)) atTop atTop := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.2
  intro n
  filter_upwards [ht.eventually_ge_atTop n, ht.eventually_ge_atTop 1] with R hn hR
  refine (Nat.cast_le (α := ℝ)).mp (le_trans ?_ (Nat.le_ceil ((log R) ^ 2)))
  change (n : ℝ) ≤ log R ^ 2
  exact le_trans hn (by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hR) hR)

private lemma square_error (k : ℕ) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, 2 * ((k : ℝ) ^ 2 + k) * (∑ p ∈ siftPrimes R, 1 / (p : ℝ) ^ 2) ≤
      ε / 4 := by
  have hs := ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).mul_left
    (2 * ((k : ℝ) ^ 2 + k))
  obtain ⟨s, hs'⟩ := summable_iff_vanishing_norm.mp hs (ε / 4) (by positivity)
  filter_upwards [large_siftStart.eventually_ge_atTop (s.sup id)] with R hR
  have hd : Disjoint (siftPrimes R) s := by
    refine Finset.disjoint_left.mpr fun p hp hs => ?_
    exact (mem_gapPrimes.mp hp).2.1.not_ge ((le_sup (f := id) hs).trans hR)
  rw [mul_sum]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hs' _ hd).le)

private lemma collision_error (k : ℕ) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ y : ℕ, 0 < y → y ≤ R ^ 200 →
      (k : ℝ) ^ 2 * (log (2 * (y : ℝ)) / log 2) * (k / (siftStart (log R) : ℝ)) ≤ ε / 4 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually eventually_largeScale, eventually_ge_atTop 2,
    ht.eventually_ge_atTop (804 * (k : ℝ) ^ 3 / (ε * log 2))] with R h hR hc y hy hY
  change LargeScale (log R) at h
  have hr : 0 < R := by omega
  have hT : 0 < log R := log_pos (by exact_mod_cast hR)
  have h₂ : log (2 * (y : ℝ)) ≤ 201 * log R := by
    rw [log_mul (by norm_num) (by positivity)]
    have h₁ := log_le_log (by positivity : 0 < (y : ℝ))
      (by exact_mod_cast hY : (y : ℝ) ≤ (R : ℝ) ^ 200)
    rw [log_pow] at h₁
    push_cast at h₁
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR : (2 : ℝ) ≤ R)]
  have h₃ := (div_le_iff₀ (by positivity : 0 < ε * log 2)).mp hc
  change 804 * (k : ℝ) ^ 3 ≤ log R * (ε * log 2) at h₃
  have h₄ := h.start_bounds.1
  refine le_trans (b := (k : ℝ) ^ 2 * (201 * log R / log 2) * (k / (log R) ^ 2)) ?_ ?_
  · gcongr
  · field_simp
    linarith

/-- For every fixed number of shifts and `0 < ε ≤ 1`, all sufficiently large
`R` satisfy the joint survival bound at error `ε`, for every `1 ≤ y ≤ R²⁰⁰`. -/
public theorem eventually_jointLaw (k : ℕ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ R : ℕ in atTop, ∀ y : ℕ, 0 < y → y ≤ R ^ 200 →
      JointLaw (siftPrimes R) k y ε := by
  filter_upwards [large_siftStart.eventually_gt_atTop 0,
    large_siftStart.eventually_ge_atTop (2 * (2 * k)), square_error (2 * k) he,
    collision_error (2 * k) he] with R hu hk hs hc y hy hy'
  refine ⟨fun p hp => (mem_gapPrimes.mp hp).1.one_lt, he.le, fun T ht hT => ?_⟩
  refine joint_survival (fun p hp =>
    ⟨(mem_gapPrimes.mp hp).1, (mem_gapPrimes.mp hp).2.1⟩) hu hk ht hT he' ?_
  have h := hc y hy hy'
  push_cast at h hs ⊢
  linarith

/-- For fixed `k`, positive `M,ε`, and all sufficiently large `R`, assume `SiftBounds R M`.
Then for every `y ≥ R¹⁰⁰`, `k² R⁶/y` is at most `ε` times the square of the independent
tuple survival probability. -/
public theorem eventually_neighbors (k : ℕ) (hm : 0 < M) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, SiftBounds R M → ∀ y : ℕ, R ^ 100 ≤ y →
      (k : ℝ) ^ 2 * ((R : ℝ) ^ 6 / y) ≤ ε * (survival (siftPrimes R) ^ k) ^ 2 := by
  let A := (k : ℝ) ^ 2 * M ^ (k * 2) / ε
  filter_upwards [eventually_gt_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (EgyptianLeastStart.scaled_log_pow_le A (k * 2))] with R hR h hs y hy
  have hr : 1 < (R : ℝ) := by exact_mod_cast hR
  have hl := log_pos hr
  have h₁ : (R : ℝ) ^ 7 ≤ y := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < R) (by decide : 7 ≤ 100)).trans hy
  refine le_trans (b := ε * (1 / (M * log R)) ^ (k * 2)) ?_ ?_
  · have hy' : 0 < (y : ℝ) := lt_of_lt_of_le (by positivity) h₁
    unfold A at h
    rw [div_pow, one_pow, mul_pow]
    field_simp at h ⊢
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (R : ℝ) ^ 6),
      mul_le_mul_of_nonneg_right h₁ he.le]
  · rw [pow_mul]
    gcongr
    exact hs.lower

end MathlibExt.NumberTheory.GapCover
