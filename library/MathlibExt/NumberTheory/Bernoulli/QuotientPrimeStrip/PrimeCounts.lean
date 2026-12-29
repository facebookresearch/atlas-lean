/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.StripScale
import MathlibExt.NumberTheory.PrimeNumberTheorem

/-!
# Uniform prime count estimate

As `X` tends to infinity, `log k / log X` tends uniformly to one for
integers `k` from the floor of `X` through the floor of `X (log X)^4`.
Apply the prime number theorem along any sequence of integers
in these intervals.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real Filter Topology

open MathlibExt.NumberTheory.PrimeNumberTheoremWanted

private lemma log_strip {X : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    {k : ℕ → ℕ} (hk : ∀ n, k n ∈ Icc ⌊X n⌋₊ ⌊X n * (log (X n) ^ 2) ^ 2⌋₊) :
    Tendsto (fun n => log (k n) / log (X n)) atTop (𝓝 1) := by
  have hlog := tendsto_log_atTop.comp hx
  have h₁ : Tendsto (fun n => 1 - log 2 / log (X n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := log 2)).div_atTop hlog)
  have h₂ : Tendsto (fun n => 1 + 4 * (log (log (X n)) / log (X n))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog).const_mul 4)
  refine h₁.squeeze' h₂ ?_ ?_
  · filter_upwards [hx.eventually_ge_atTop 2] with n hn
    have h : (⌊X n⌋₊ : ℝ) ≤ k n := Nat.cast_le.mpr (mem_Icc.mp (hk n)).1
    have hle : X n / 2 ≤ k n := by linarith [Nat.lt_floor_add_one (X n)]
    have hl := log_le_log (by linarith : 0 < X n / 2) hle
    rw [log_div (by linarith) (by norm_num)] at hl
    have hp := log_pos (by linarith : 1 < X n)
    rw [← div_self hp.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hl hp.le
  filter_upwards [hx.eventually_ge_atTop 2] with n hn
  have hp := log_pos (by linarith : 1 < X n)
  have h₀ : 0 < X n := by linarith
  have hm := mem_Icc.mp (hk n)
  have h : (⌊X n⌋₊ : ℝ) ≤ k n := Nat.cast_le.mpr hm.1
  have hle : (k n : ℝ) ≤ X n * (log (X n) ^ 2) ^ 2 :=
    (Nat.le_floor_iff (by positivity)).mp hm.2
  have hl := log_le_log (by linarith [Nat.lt_floor_add_one (X n)] : 0 < (k n : ℝ)) hle
  rw [log_mul h₀.ne' (by positivity), log_pow, log_pow] at hl
  norm_num at hl
  rw [← div_self hp.ne', ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hp.le

/-- For each `ε > 0` and all sufficiently large real `X`, the prime count up to `k` multiplied
by `log X` differs from `k` by at most `ε k` simultaneously for every integer `k` between the
natural floors of `X` and `X (log X)^4`, inclusive, by `prime_number_theorem`. -/
theorem uniform_prime_count {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ k ∈ Icc ⌊X⌋₊ ⌊X * (log X ^ 2) ^ 2⌋₊,
      |(k.primeCounting : ℝ) * log X - k| ≤ ε * k := by
  by_contra h
  obtain ⟨X, hx, hf⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  push Not at hf
  choose k hk herr using hf
  have hkt := tendsto_atTop_mono (fun n => (mem_Icc.mp (hk n)).1)
    (tendsto_nat_floor_atTop.comp hx)
  have hp : Tendsto (fun n => ((k n).primeCounting : ℝ) / (k n / log (k n) : ℝ))
      atTop (𝓝 1) := by
    have hz : ∀ᶠ k : ℕ in atTop, (k : ℝ) / log k ≠ 0 := by
      filter_upwards [eventually_gt_atTop 1] with t ht
      have ht' : 1 < (t : ℝ) := by exact_mod_cast ht
      exact (div_pos (by linarith) (log_pos ht')).ne'
    exact ((Asymptotics.isEquivalent_iff_tendsto_one hz).mp prime_number_theorem).comp hkt
  have ht : Tendsto (fun n => ((k n).primeCounting : ℝ) * log (X n) / k n)
      atTop (𝓝 1) := by
    have H := hp.div (log_strip hx hk) one_ne_zero
    rw [div_one] at H
    refine H.congr' ?_
    filter_upwards [hkt.eventually_gt_atTop 1, hx.eventually_gt_atTop 1] with n hn hn'
    have h₁ : 1 < (k n : ℝ) := by exact_mod_cast hn
    have h₂ := log_pos h₁
    have h₃ := log_pos hn'
    simp only [Pi.div_apply]
    field_simp
  obtain ⟨n, ht', hn⟩ := ((Metric.tendsto_nhds.mp ht ε he).and
    (hkt.eventually_gt_atTop 0)).exists
  have h₀ : 0 < (k n : ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq, div_sub_one h₀.ne', abs_div, abs_of_pos h₀, div_lt_iff₀ h₀] at ht'
  exact (herr n).not_ge ht'.le

end MathlibExt.NumberTheory.QuotientPrimeStrip
