/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Counting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Primes with smooth predecessors

We average over prime divisors of the predecessor lying between two powers of the upper
endpoint. Both exponents are slightly below one half, but large enough that the complementary
factor is also below the smoothness threshold.
-/

open Filter Real
open Chebyshev (isLittleO_psi_sub_theta_id psi_le_const_mul_self)

namespace MetaMathlibExt

open SmoothShiftedPrimes

/-- **Many primes $q$ with $q - 1$ smooth.** Let $1 < \theta < 2$. There are real constants
$\gamma > 0$ and $Y$ such that for every real $y > Y$, the number of primes $q$ with
$y^\theta / \log y \le q \le y^\theta$ such that every prime divisor of $q - 1$ is at most $y$
is at least $\gamma y^\theta / \log(y^\theta)$.

Source: Thomas Wright, *Carmichael Numbers with a Prime Number of Prime Factors*, INTEGERS 24
(2024), Article A97, Lemma 1 (`integers-2024-A97-lem-1`), citing Wright (2018), Lemma 5.1
(not read; unverified) and Wright (2013), Lemma 2.1 (not read; unverified). -/
public theorem exists_card_smooth_shifted_primes_ge (θ : ℝ) (hθ : θ ∈ Set.Ioo 1 2) :
    ∃ γ Y : ℝ, 0 < γ ∧ ∀ y : ℝ, Y < y →
      γ * y ^ θ / Real.log (y ^ θ) ≤
        ({q : ℕ | q.Prime ∧ y ^ θ / Real.log y ≤ q ∧ (q : ℝ) ≤ y ^ θ ∧
          ∀ p : ℕ, p.Prime → p ∣ q - 1 → (p : ℝ) ≤ y}.ncard : ℝ) := by
  obtain ⟨hθ₁, hθ₂⟩ := hθ
  have hθ₀ := zero_lt_one.trans hθ₁
  have hi : 1 / 2 < 1 / θ := one_div_lt_one_div_of_lt hθ₀ hθ₂
  let δ := min (1 / 32 : ℝ) ((1 / θ - 1 / 2) / 2)
  have hd : 0 < δ := lt_min (by norm_num) (by linarith)
  have hd₁ : δ ≤ 1 / 32 := min_le_left ..
  have hd₂ : δ ≤ (1 / θ - 1 / 2) / 2 := min_le_right ..
  let b := 1 / 2 - δ
  let a := 3 * b / 2 - 1 / 4
  have hb : 7 / 16 < b := by unfold b; linarith
  have hb' : b < 1 / 2 := by unfold b; linarith
  have ha : 1 / 4 < a := by unfold a; linarith
  have hab : a < b := by unfold a; linarith
  have hs : 1 / 2 + 2 * b - a < 1 := by unfold a; linarith
  have hsmall : 1 - 1 / θ < a := by unfold a b; linarith
  let γ := (b - a) / 32
  have hγ : 0 < γ := by unfold γ; linarith
  have ht := tendsto_rpow_atTop hθ₀
  have h : ∀ᶠ y : ℝ in atTop, γ * y ^ θ / log (y ^ θ) ≤
      ({q : ℕ | q.Prime ∧ y ^ θ / log y ≤ q ∧ (q : ℝ) ≤ y ^ θ ∧
        ∀ p : ℕ, p.Prime → p ∣ q - 1 → (p : ℝ) ≤ y}.ncard : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), ht.eventually_ge_atTop 131072,
      (tendsto_log_atTop.comp ht).eventually_ge_atTop (28 / γ),
      tendsto_log_atTop.eventually_ge_atTop ((log 4 + 4) / γ),
      ht.eventually (isLittleO_psi_sub_theta_id.bound hγ),
      ht.eventually (eventually_moduli ha hab hb hb' hs)] with y hy hx hl hz hp hm
    obtain ⟨S, hS, hmass, he⟩ := hm
    have hy' := zero_lt_one.trans hy
    have hx' := rpow_pos_of_pos hy' θ
    have hxy : y ^ θ / y < (y ^ θ) ^ a := by
      rw [← rpow_mul hy'.le, div_lt_iff₀ hy']
      have hmul := (sub_lt_iff_lt_add.mp hsmall)
      have h₁ := mul_lt_mul_of_pos_left hmul hθ₀
      rw [mul_add, mul_one, mul_one_div, div_self hθ₀.ne'] at h₁
      simpa [rpow_add hy'] using rpow_lt_rpow_of_exponent_lt hy h₁
    have hyy : (y ^ θ) ^ b ≤ y := by
      rw [← rpow_mul hy'.le]
      have h₁ := mul_lt_mul_of_pos_left hb' hθ₀
      simpa using rpow_le_rpow_of_exponent_le hy.le (show θ * b ≤ 1 by linarith)
    refine count_le (by linarith only [hx]) hy' (S := S) ?_ hγ ?_ ?_ ?_ ?_ he
    · intro p h
      obtain ⟨hpr, hlo, hhi⟩ := hS p h
      exact ⟨hpr, hxy.trans hlo, hhi.trans hyy⟩
    · rw [mul_comm]
      exact (div_le_iff₀ hγ).mp hl
    · simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_pos hx'] at hp
      exact (le_abs_self _).trans hp
    · have hylog := log_pos hy
      refine (psi_le_const_mul_self (by positivity : 0 ≤ y ^ θ / log y)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hylog]
      have h₁ := (div_le_iff₀ hγ).mp hz
      nlinarith only [mul_le_mul_of_nonneg_right h₁ hx'.le]
    · convert hmass using 1
      unfold γ
      ring
  obtain ⟨Y, hY⟩ := eventually_atTop.mp h
  exact ⟨γ, Y, hγ, fun y hy ↦ hY y hy.le⟩

end MetaMathlibExt
