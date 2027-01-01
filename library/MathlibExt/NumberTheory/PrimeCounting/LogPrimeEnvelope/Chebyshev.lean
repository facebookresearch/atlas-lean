/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Majorant
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound for Chebyshev's theta function on a finite interval

Each threshold `d` in the floor sum majorant contributes exactly `ψ(y / d)`.
The existing explicit estimates suffice for these auxiliary terms. Their total
cost is controlled by the reciprocal sum of the thresholds.
-/

namespace MetaMathlibExt.LogPrimeEnvelope

open Real Finset Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

private theorem threshold {d : ℕ} (hd : 0 < d) (y : ℝ) :
    ∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k * (if d ≤ ⌊y⌋₊ / k then (1 : ℝ) else 0) = ψ (y / d) := by
  have he : {k ∈ Ioc 0 ⌊y⌋₊ | d ≤ ⌊y⌋₊ / k} = Ioc 0 (⌊y⌋₊ / d) := by
    ext k
    rw [mem_filter, mem_Ioc, mem_Ioc]
    constructor
    · rintro ⟨⟨hk, _⟩, h⟩
      rw [Nat.le_div_iff_mul_le hd, mul_comm]
      exact ⟨hk, (Nat.le_div_iff_mul_le hk).mp h⟩
    · rintro ⟨hk, h⟩
      refine ⟨⟨hk, h.trans (Nat.div_le_self _ _)⟩, ?_⟩
      rw [Nat.le_div_iff_mul_le hk, mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp h
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, he, psi, Nat.floor_div_natCast]

private theorem psi_upper {z : ℝ} (hz : 7000000000 ≤ z) (hl : log z ≤ 46) :
    ψ z ≤ 1.11 * z := by
  have hz₀ : 0 ≤ z := by linarith
  have h₁ := (ExplicitPrimeEstimates.theta_bounds z (by linarith)).1
  have h₂ := psi_sub_theta_le (show 1 ≤ z by linarith)
  have hs : 80000 ≤ √z := by
    rw [Real.le_sqrt (by norm_num) hz₀]
    linarith
  have h₃ := mul_le_mul_of_nonneg_left hl (sqrt_nonneg z)
  have h₄ := mul_le_mul_of_nonneg_left hs (sqrt_nonneg z)
  have h₅ : 0 ≤ log z := log_nonneg (by linarith)
  have h₆ := mul_le_mul_of_nonneg_left hl h₅
  nlinarith only [h₁, h₂, h₃, h₄, h₆, hl, hz, sq_sqrt hz₀]

private theorem psi_div_upper {y : ℝ} (hy : 10 ^ 16 ≤ y) (hy' : log y ≤ 46)
    {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 1310720) : ψ (y / d) ≤ 1.11 * y * (1 / d) := by
  have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (d : ℝ) ≤ 1310720 := by exact_mod_cast hd'
  have h₃ : 7000000000 ≤ y / d := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < d)]
    linarith
  rw [mul_one_div, mul_div_assoc]
  exact psi_upper h₃ ((log_le_log (by linarith) (div_le_self (by linarith) h₁)).trans hy')

private theorem steps_upper {y : ℝ} (hy : 10 ^ 16 ≤ y) (hy' : log y ≤ 46)
    (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d ∧ d ≤ 1310720) :
    ∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k * (countSteps l (⌊y⌋₊ / k) : ℝ) ≤
      1.11 * y * weight l := by
  induction l with
  | nil => simp [countSteps, weight]
  | cons d l ih =>
    specialize ih fun e he => hl e (List.mem_cons_of_mem _ he)
    obtain ⟨hd, hd'⟩ := hl d List.mem_cons_self
    simp only [countSteps, weight, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_ite,
      Int.cast_one, Int.cast_zero, mul_add, sum_add_distrib] at ih ⊢
    rw [threshold hd]
    exact add_le_add (psi_div_upper hy hy' hd hd') ih

private theorem logFacts_upper (y : ℝ) :
    logFacts pos y - logFacts neg y ≤ ψ y +
      (∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k * (countSteps steps (⌊y⌋₊ / k) : ℝ)) +
        ψ (y / 1310720) * 1384 := by
  have ht := threshold (d := 1310720) (by decide) y
  norm_num only [Nat.cast_ofNat] at ht
  rw [logFacts_eq, logFacts_eq, ← ht, Finset.sum_mul, ← sum_sub_distrib]
  change _ ≤ (∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k) + _ + _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  let u := ⌊y⌋₊ / k
  have h := Int.cast_le (R := ℝ) |>.mpr (majorant u)
  push_cast at h
  have he : (if 1310720 ≤ u then (1384 : ℝ) else 0) =
      (if 1310720 ≤ u then (1 : ℝ) else 0) * 1384 := by split <;> norm_num
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_left h (vonMangoldt_nonneg (n := k))
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc] at hm
  exact hm

/-- For `y ≥ 10^16` and `log y ≤ 46`, Chebyshev's theta function is
at least `0.9925 * y`. -/
public theorem theta_lower {y : ℝ} (hy : 10 ^ 16 ≤ y) (hy' : log y ≤ 46) :
    0.9925 * y ≤ θ y := by
  have hy₀ : 0 ≤ y := by linarith
  have h₁ := (logFacts_lower hy hy').trans (logFacts_upper y)
  have h₂ := steps_upper hy hy' steps steps_bounds
  have h₃ := psi_div_upper hy hy' (d := 1310720) (by decide) le_rfl
  norm_num only [Nat.cast_ofNat] at h₃
  have h₄ := mul_le_mul_of_nonneg_left step_cost (show 0 ≤ 1.11 * y by positivity)
  have hψ : 0.99977 * y ≤ ψ y + 1.11 * 0.00631 * y := by
    linarith only [h₁, h₂, h₃, h₄]
  have hs : 10 ^ 8 ≤ √y := by
    rw [Real.le_sqrt (by norm_num) hy₀]
    linarith
  have h₅ := psi_sub_theta_le (show 1 ≤ y by linarith)
  have h₆ := mul_le_mul_of_nonneg_right hs (sqrt_nonneg y)
  have h₇ := mul_le_mul_of_nonneg_left hy' (sqrt_nonneg y)
  nlinarith only [hψ, h₅, h₆, h₇, sq_sqrt hy₀, hy₀]

end MetaMathlibExt.LogPrimeEnvelope
