/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BurgessPolyaVinogradovReSumDivPrimesCpowLe

/-!
# Tests for the upper bound for twisted prime sums with real coefficients

We derive from `MetaMathlibExt.re_sum_div_primes_cpow_le` the form without `λ`, and the upper
and lower bounds for the real part of the twisted prime sum with all coefficients `1`.
-/

open MetaMathlibExt Real

namespace MathlibExtTest.NumberTheory.BurgessPolyaVinogradovReSumDivPrimesCpowLe

/-- The prime `2` is at most `exp (1 / α)` for `0 < α ≤ 1`. -/
private lemma two_mem {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    2 ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor ?_), Nat.prime_two⟩
  have h1 := add_one_le_exp (1 / α)
  have h2 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα₀]; linarith
  push_cast
  linarith

/-- With `λ` chosen as the ratio of the two prime sums, the bound becomes
`(1 - K) log (1 / α) + (2 + 2K) log log (|τ| + 3) + 7.28 + K ∑ g(p) / p`. -/
private theorem re_sum_le_add_mul_sum {K : ℝ}
    (hK : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K)
    {g : ℕ → ℝ} (hg : ∀ p, p.Prime → |g p| ≤ 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (τ : ℝ) :
    (∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime,
        (g p : ℂ) / (p : ℂ) ^ (1 + τ * Complex.I)).re ≤
      (1 - K) * log (1 / α) + (2 + 2 * K) * log (log (|τ| + 3)) + 7.28 +
        K * ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, g p / p := by
  set s := (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime
  set S := ∑ p ∈ s, (1 : ℝ) / p
  set G := ∑ p ∈ s, g p / p
  have hS : 0 < S := Finset.sum_pos' (fun p _ => by positivity) ⟨2, two_mem hα₀ hα₁, by norm_num⟩
  have hsplit : ∑ p ∈ s, (1 - g p) / p = S - G := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => sub_div _ _ _
  have hlamS : (S - G) / S * S = S - G := div_mul_cancel₀ _ hS.ne'
  have h := re_sum_div_primes_cpow_le hK hg hα₀ hα₁ (lam := (S - G) / S)
    (by rw [hsplit, hlamS]) τ
  rw [log_exp] at h
  linear_combination h + (-K) * hlamS

/-- With all coefficients `1` (so `λ = 0`), the real part of `∑ p ^ (-(1 + τ i))` is at most
`(1 - K) log (1 / α) + (2 + 2K) log log (|τ| + 3) + 7.28 + K ∑ 1 / p`. -/
example {K : ℝ} (hK : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (τ : ℝ) :
    (∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime,
        1 / (p : ℂ) ^ (1 + τ * Complex.I)).re ≤
      (1 - K) * log (1 / α) + (2 + 2 * K) * log (log (|τ| + 3)) + 7.28 +
        K * ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
  have h := re_sum_div_primes_cpow_le hK (g := fun _ => 1) (fun _ _ => by norm_num) hα₀ hα₁
    (lam := 0) (by simp) τ
  rw [log_exp] at h
  push_cast at h
  linarith

/-- With all coefficients `-1` (so `λ = 2`), the theorem bounds the same real part from below by
`-(1 - K) log (1 / α) - (2 + 2K) log log (|τ| + 3) - 7.28 + K ∑ 1 / p`. -/
example {K : ℝ} (hK : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (τ : ℝ) :
    -((1 - K) * log (1 / α) + (2 + 2 * K) * log (log (|τ| + 3)) + 7.28) +
        K * ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
      (∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime,
        1 / (p : ℂ) ^ (1 + τ * Complex.I)).re := by
  have hlam : ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, (1 - (fun _ => (-1 : ℝ)) p) / p =
      2 * ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h := re_sum_div_primes_cpow_le hK (g := fun _ => -1) (fun _ _ => by norm_num) hα₀ hα₁
    hlam τ
  rw [log_exp] at h
  have hneg : ∀ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime,
      (((fun _ => (-1 : ℝ)) p : ℝ) : ℂ) / (p : ℂ) ^ (1 + τ * Complex.I) =
        -(1 / (p : ℂ) ^ (1 + τ * Complex.I)) := fun p _ => by push_cast; ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, Complex.neg_re] at h
  linarith

/-- On the real axis, the sum with `g(p) = 1` for `p ≡ 1 (mod 4)` and `-1` otherwise is at most
`(1 - K) log (1 / α) + (2 + 2K) log log 3 + 7.28 + K ∑ g(p) / p`. -/
example {K : ℝ} (hK : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - K| = 1 - K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime,
        ((if p % 4 = 1 then 1 else -1 : ℝ) : ℂ) / (p : ℂ) ^ (1 + (0 : ℝ) * Complex.I)).re ≤
      (1 - K) * log (1 / α) + (2 + 2 * K) * log (log 3) + 7.28 +
        K * ∑ p ∈ (Finset.Iic ⌊exp (1 / α)⌋₊).filter Nat.Prime,
          (if p % 4 = 1 then 1 else -1 : ℝ) / p := by
  have h := re_sum_le_add_mul_sum hK (g := fun p => if p % 4 = 1 then 1 else -1)
    (fun p _ => by split_ifs <;> norm_num) hα₀ hα₁ 0
  simpa using h

end MathlibExtTest.NumberTheory.BurgessPolyaVinogradovReSumDivPrimesCpowLe
