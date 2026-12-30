/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceBilinear
import Mathlib.Tactic

/-!
# Short multipliers on the minor arcs

For large `X` and `s ≥ 1`, take a unit complex frequency on the minor arcs and two
controlled factors. Support of the first factor up to `X^512` allows the minor arc
condition at every nonzero term. If the second factor is one or the logarithm on
positive integers, its weighted geometric sum on the long interval is small.
-/

open Finset Real Filter

namespace MathlibExt.Combinatorics.PrimeWalk

variable {s X : ℝ} {z : ℂ} {a b : ℕ → ℝ}

/-- For sufficiently large scales every natural index up to `X^512` is below the cutoff. -/
public lemma cutoff_large :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ X ^ 512 → n < cutoff X := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Real.isLittleO_pow_exp_atTop (n := 512)).bound one_pos] with X hx hb
  intro n hn
  have h : X ^ 512 ≤ exp X := by
    simpa [Real.norm_eq_abs, abs_of_pos hx, abs_of_pos (exp_pos _)] using hb
  have he : exp (4 * X) ≤ (cutoff X : ℝ) := Nat.le_ceil _
  exact_mod_cast (hn.trans h).trans_lt
    ((Real.exp_lt_exp.mpr (show X < 4 * X by linarith)).trans_le he)

private lemma restrict_first (hc : ∀ n : ℕ, (n : ℝ) ≤ X ^ 512 → n < cutoff X)
    (ha : ∀ n : ℕ, a n ≠ 0 → (n : ℝ) ≤ X ^ 512) (s : ℝ) (z : ℂ) (b : ℕ → ℝ)
    (M : ℕ) (J : Finset ℕ) :
    bilinear s z a b (range M) J = bilinear s z a b (range (min M (cutoff X))) J := by
  unfold bilinear
  symm
  apply sum_subset (range_mono (min_le_left ..))
  intro n hn hn'
  have hz : a n = 0 := by
    by_contra h
    exact hn' (mem_range.mpr (lt_min (mem_range.mp hn) (hc n (ha n h))))
  simp [hz]

/-- For sufficiently large `X`, a unit complex number on the minor arcs and `s ≥ 1`
give a bilinear bound of `X^8 + 1` on every pair of initial intervals with controlled
coefficients, if the first sequence is supported up to `X^512` and the second is
`(log n)^k` for positive `n`, with `k ≤ 1`. -/
public theorem typeI_bound :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℂ}, ‖z‖ = 1 → Minor X z →
      ∀ {s : ℝ}, 1 ≤ s → ∀ {a b}, Controlled a → Controlled b →
      (∀ n : ℕ, a n ≠ 0 → (n : ℝ) ≤ X ^ 512) →
      ∀ k : ℕ, k ≤ 1 → (∀ n : ℕ, 0 < n → b n = log n ^ k) →
      ∀ M N : ℕ, ‖bilinear s z a b (range M) (range N)‖ ≤ X ^ 8 + 1 := by
  filter_upwards [eventually_ge_atTop (100 : ℝ), cutoff_large, long_kernel] with X hx hc hl
  intro z hz h s hs a b ha hb ha' k hk hb' M N
  have hp : 0 < X := by linarith
  have ht := hc 0 (by rw [Nat.cast_zero]; positivity)
  let D := min M (cutoff X)
  rw [restrict_first hc ha', bilinear_swap, bilinear_split _ _ _ _ _ N (cutoff X)]
  refine (norm_add_le ..).trans (add_le_add
    (short_bilinear hx hz hs hb ha (min_le_right ..) (min_le_right ..)) ?_)
  rw [bilinear_swap]
  calc
    _ ≤ ∑ m ∈ range D, rho s m * |a m| * (X ^ 400)⁻¹ := by
      apply norm_sum_le_of_le
      intro m _
      by_cases hm : a m = 0
      · simp [hm]
      have hm' : 0 < m := Nat.pos_of_ne_zero (by
        rintro rfl
        simpa [hm] using ha 0)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (rho_nonneg ..)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (rho_nonneg ..) (abs_nonneg _))
      refine le_trans (le_of_eq (congrArg norm ?_)) (hl (show ‖z ^ m‖ = 1 by
        rw [norm_pow, hz, one_pow]) (by linarith [h m hm' (ha' m hm), exp_pos (-X)]) hs k hk N)
      apply sum_congr rfl
      intro n hn
      rw [hb' n (ht.trans_le (mem_Ico.mp hn).1), Complex.ofReal_pow, ← pow_mul, ← pow_mul,
        Nat.mul_comm]
    _ ≤ X ^ 4 * (X ^ 400)⁻¹ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (short_bound hx hs ha (min_le_right M _)) (by positivity)
    _ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by linarith) (by decide)

/-- For large `X`, the sum of reciprocal powers times a controlled sequence supported
up to `X^512` and twisted by a unit complex phase has norm at most `X^4` on every
initial interval if `s ≥ 1`. -/
public theorem short_linear :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℂ}, ‖z‖ = 1 → ∀ {s : ℝ}, 1 ≤ s →
      ∀ {a}, Controlled a → (∀ n : ℕ, a n ≠ 0 → (n : ℝ) ≤ X ^ 512) →
      ∀ N : ℕ, ‖∑ n ∈ range N, (rho s n : ℂ) * a n * z ^ n‖ ≤ X ^ 4 := by
  filter_upwards [eventually_ge_atTop (100 : ℝ), cutoff_large] with X hx hc
  intro z hz s hs a ha ha' N
  rw [← sum_subset (range_mono (min_le_left N (cutoff X))) (by
    intro n hn hn'
    have hn0 : a n = 0 := by
      by_contra h
      exact hn' (mem_range.mpr (lt_min (mem_range.mp hn) (hc n (ha' n h))))
    simp [hn0])]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rho_nonneg ..)]
  exact short_bound hx hs ha (min_le_right ..)

end MathlibExt.Combinatorics.PrimeWalk
