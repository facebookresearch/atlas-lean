/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.PrimeCounts

/-!
# Asymptotic count of large prime factors

Write `X = √n`. On the strip with `L = (log X)²`, combine the digit
count estimate with the uniform prime count and the telescoping sum
of the weights. The normalized count tends to one. Replacing
`log X` by `(log n)/2` gives the constant two.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real Filter Topology Asymptotics MetaMathlibExt
open ArithmeticFunction (cardDistinctFactors)

private lemma scaled_error {X δ : ℝ} {n R : ℕ} (a : Scale X (log X ^ 2) R)
    (hn : X ^ 2 = n) (hx : 0 < X) (hl : 1 ≤ log X) (he : 0 ≤ δ)
    (hp : ∀ k ∈ Icc ⌊X⌋₊ ⌊X * (log X ^ 2) ^ 2⌋₊,
      |(k.primeCounting : ℝ) * log X - k| ≤ δ * k) :
    |(cardDistinctFactors (bernoulliDiffDenominatorLargePart n) : ℝ) * log X / X - 1| ≤
      10 / log X + 3 * δ := by
  let L := log X ^ 2
  let A : ℝ := cardDistinctFactors (bernoulliDiffDenominatorLargePart n)
  let P := ∑ p ∈ (window X L).filter Nat.Prime, weight X p
  let S := ∑ p ∈ window X L, weight X p
  have h₀ : 0 < log X := by linarith
  have h₁ : |(A - P) * log X| ≤ 8 * X / L ^ 2 * log X := by
    rw [abs_mul, abs_of_pos h₀]
    exact mul_le_mul_of_nonneg_right (a.compare hn) h₀.le
  have h₂ : |P * log X - S| ≤ 3 * δ * X :=
    weighted_error a.floor_lt hx.le (Nat.lt_floor_add_one X).le he hp
  have h₃ : |S - X| ≤ 2 * X / L ^ 2 := a.total
  have hL : log X ^ 2 ≤ L ^ 2 := by
    unfold L
    rw [← pow_mul]
    exact pow_le_pow_right₀ hl (by decide)
  have hL' := (le_self_pow₀ hl (by decide : (2 : ℕ) ≠ 0)).trans hL
  rw [div_sub_one hx.ne', abs_div, abs_of_pos hx, div_le_iff₀ hx]
  calc
    |A * log X - X| ≤ 8 * X / L ^ 2 * log X + 3 * δ * X + 2 * X / L ^ 2 := by
      rw [abs_le] at h₁ h₂ h₃ ⊢
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
    _ ≤ 8 * X / (log X) ^ 2 * log X + 3 * δ * X + 2 * X / log X := by gcongr
    _ = (10 / log X + 3 * δ) * X := by field_simp; ring

private lemma ratio :
    Tendsto (fun n : ℕ => (cardDistinctFactors (bernoulliDiffDenominatorLargePart n) : ℝ) *
      log √(n : ℝ) / √(n : ℝ)) atTop (𝓝 1) := by
  have H : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have H' := tendsto_log_atTop.comp H
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hδ : 0 < ε / 8 := by positivity
  filter_upwards [H.eventually eventually_scale, H.eventually (uniform_prime_count hδ),
    H.eventually_gt_atTop 0, H'.eventually_ge_atTop 1, H'.eventually_ge_atTop (20 / ε)]
    with n a hp hx hl hb
  rw [Real.dist_eq]
  refine (scaled_error a (sq_sqrt (Nat.cast_nonneg n)) hx hl hδ.le hp).trans_lt ?_
  have ht : 10 / log √(n : ℝ) ≤ ε / 2 := by
    simp only [Function.comp_apply] at hl hb
    rw [div_le_iff₀ he] at hb
    rw [div_le_iff₀ (by linarith : 0 < log √(n : ℝ))]
    linarith
  linarith

/-- As `n` tends to infinity, the number of distinct prime factors of
the large part of the Bernoulli difference denominator is asymptotic
to `2 √n / log n`. -/
theorem large_part_asymptotic :
    (fun n : ℕ => (cardDistinctFactors (bernoulliDiffDenominatorLargePart n) : ℝ)) ~[atTop]
      fun n : ℕ => 2 * √(n : ℝ) / log n := by
  have hz : ∀ᶠ n : ℕ in atTop, 2 * √(n : ℝ) / log n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    exact (div_pos (by positivity) (log_pos hn')).ne'
  refine (isEquivalent_iff_tendsto_one hz).mpr (ratio.congr' ?_)
  filter_upwards with n
  simp only [Pi.div_apply, log_sqrt (Nat.cast_nonneg n), div_div_eq_mul_div]
  ring

end MathlibExt.NumberTheory.QuotientPrimeStrip
