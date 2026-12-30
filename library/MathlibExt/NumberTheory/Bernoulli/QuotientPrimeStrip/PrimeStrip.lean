/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.StripBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unweighted prime sums on the strip

Subtract the contribution of nonprimes using the Chebyshev functions.
Under the scale assumptions the logarithm of each prime in the strip
is at least one. A bounded nonincreasing weight removes this factor
by summation by parts.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_apply_prime)

variable {X L h : ℝ} {s : Finset ℕ} {R : ℕ}

namespace Scale

private lemma powers (a : Scale X L R) (hs : Strip X L s) (h : ℝ) :
    ‖∑ n ∈ s.filter (fun n => ¬ n.Prime), (Λ n : ℂ) * (𝐞 (h * X ^ 2 / n) : ℂ)‖ ≤
      X / L ^ 80 := by
  have hl : 1 ≤ L := by linarith [a.low]
  have hx : 1 ≤ X := hl.trans (a.le_width.trans a.width_le)
  have hz : 1 ≤ X * L ^ 2 := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hl)
  have hp : L ^ 100 ≤ √X := le_sqrt_of_sq_le (by rw [← pow_mul]; exact a.power_le)
  have h₀ : 0 < L := by linarith
  have hx₀ : 0 < X := by linarith
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg]
  refine le_trans ?_ ((Chebyshev.psi_sub_theta_le hz).trans ?_)
  · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hm, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp (a.subset hs hm)), hp⟩
  rw [sqrt_mul hx₀.le, sqrt_sq h₀.le, le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * (√X * L) * L * L ^ 80 := by gcongr; exact a.high
    _ = √X * (2 * L ^ 82) := by ring
    _ ≤ √X * (L ^ 18 * L ^ 82) := by
      have ht : 2 ≤ L ^ 18 := (show 2 ≤ L by linarith [a.low]).trans (le_self_pow₀ hl (by decide))
      gcongr
    _ ≤ √X * √X := by rw [← pow_add]; gcongr
    _ = X := mul_self_sqrt hx₀.le

private lemma weighted_primes (a : Scale X L R) (hs : Strip X L s)
    (hh : 1 ≤ h) (hh' : h ≤ R) :
    ‖∑ n ∈ s.filter Nat.Prime, (Λ n : ℂ) * (𝐞 (h * X ^ 2 / n) : ℂ)‖ ≤ 2 * (X / L ^ 80) := by
  have he := sum_filter_add_sum_filter_not s Nat.Prime
    (fun n => (Λ n : ℂ) * (𝐞 (h * X ^ 2 / n) : ℂ))
  rw [eq_sub_of_add_eq he, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (a.mangoldt hs hh hh') (a.powers hs h))

/-- On every strip with these scales, for `1 ≤ h ≤ R`, the unweighted
prime sum of the reciprocal character has norm at most `4 X / L^80`,
by `Chebyshev.psi_sub_theta_le` and `weighted_sum`. -/
theorem primes (a : Scale X L R) (hs : Strip X L s) (hh : 1 ≤ h) (hh' : h ≤ R) :
    ‖∑ p ∈ s.filter Nat.Prime, (𝐞 (h * X ^ 2 / p) : ℂ)‖ ≤ 4 * X / L ^ 80 := by
  have hx := a.low.trans (a.le_width.trans a.width_le)
  have hx₀ : 0 < X := by linarith
  let N := ⌊X * L ^ 2⌋₊
  let w (p : ℕ) := 1 / max 1 (log p)
  have hw (p : ℕ) : w p ∈ Set.Icc (0 : ℝ) 1 := by
    have H : 1 ≤ max 1 (log p) := le_max_left _ _
    exact ⟨by unfold w; positivity, (div_le_one (by linarith)).mpr H⟩
  have hm : Antitone w := by
    intro p q hpq
    have hmono : log p ≤ log q := by
      rcases eq_or_ne p 0 with rfl | hp
      · simpa using log_natCast_nonneg q
      exact log_le_log (by positivity) (by exact_mod_cast hpq)
    unfold w
    gcongr
  let f (p : ℕ) := (Λ p : ℂ) * (𝐞 (h * X ^ 2 / p) : ℂ)
  have hf (m : ℕ) :
      ‖∑ p ∈ (s.filter Nat.Prime).filter (· < m), f p‖ ≤ 2 * (X / L ^ 80) := by
    have hs' : Strip X L (s.filter (· < m)) := by
      refine ⟨⟨?_⟩, fun _ ht => hs.bounds _ (mem_filter.mp ht).1⟩
      intro i hi j hj t ht
      simp only [mem_coe, mem_filter] at hi hj ⊢
      exact ⟨hs.interval.out hi.1 hj.1 ht, ht.2.trans_lt hj.2⟩
    rw [filter_comm]
    exact a.weighted_primes hs' hh hh'
  have hb := weighted_sum (s := s.filter Nat.Prime) (N := N)
    (fun p hp => (mem_Icc.mp (a.subset hs (mem_filter.mp hp).1)).2)
    (Or.inr hm) (hw 0) (hw N) (by positivity) hf
  rw [show 4 * X / L ^ 80 = 2 * 1 * (2 * (X / L ^ 80)) by ring]
  refine le_trans (le_of_eq (congrArg norm ?_)) hb
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ht, hprime⟩ := mem_filter.mp hp
  have hp₀ := hx₀.trans (hs.bounds p ht).1
  have hp₁ : 1 ≤ log p := (le_log_iff_exp_le hp₀).2
    (exp_one_lt_three.le.trans (by linarith [(hs.bounds p ht).1]))
  unfold f w
  rw [max_eq_right hp₁, vonMangoldt_apply_prime hprime, ← mul_assoc, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ (by linarith : log p ≠ 0), Complex.ofReal_one, one_mul]

end Scale

end MathlibExt.NumberTheory.QuotientPrimeStrip
