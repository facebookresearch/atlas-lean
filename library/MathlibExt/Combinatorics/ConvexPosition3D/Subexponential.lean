/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.BinomialBlocks
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fixed-block binomial bounds exclude eventual exponential growth

The block length is chosen before its constant multiplier. A strict gap between two
exponential bases then absorbs the multiplier on sufficiently large multiples of that length.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Filter

/-- **Refuting exponential growth by block bounds.** Let $f$ be natural-valued. Suppose each
block length $L$ has a constant $C$ such that $f(Lm)\le C(\binom{(L+1)m}{m}^6+3)$ for all $m$.
There is no $c>0$ such that $f(n)>(1+c)^n$ for all sufficiently large $n$. -/
public theorem not_exponential_of_block_bounds (f : ℕ → ℕ)
    (hf : ∀ L : ℕ, ∃ C : ℕ, ∀ m : ℕ, f (L * m) ≤ C * ((((L + 1) * m).choose m) ^ 6 + 3)) :
    ¬ ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (1 + c) ^ n < (f n : ℝ) := by
  rintro ⟨c, hc, he⟩
  let b := 1 + c / 2
  have hb : 1 < b := by dsimp [b]; linarith
  have hsmall : b < 1 + c := by dsimp [b]; linarith
  obtain ⟨L, hL, hbin⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (eventually_choose_blocks_le_pow hb 1 6)).exists
  obtain ⟨C, hC⟩ := hf L
  let r := (1 + c) / b
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hr : 1 < r := (one_lt_div hb0).mpr hsmall
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  obtain ⟨m, hm, hfactor⟩ := ((eventually_ge_atTop M).and
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop (4 * C : ℝ))).exists
  have hlen : m ≤ L * m := Nat.le_mul_of_pos_left _ hL
  have hfactor' := hfactor.trans (pow_le_pow_right₀ hr.le hlen)
  have hpow : 1 ≤ b ^ (L * m) := one_le_pow₀ hb.le
  apply (hM _ (hm.trans hlen)).not_ge
  calc
    (f (L * m) : ℝ) ≤ C * (((((L + 1) * m).choose m : ℝ) ^ 6) + 3) := by exact_mod_cast hC m
    _ ≤ C * (b ^ (L * m) + 3) := by gcongr; simpa using hbin m
    _ ≤ (4 * C : ℝ) * b ^ (L * m) := by
      have hnon := mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (sub_nonneg.mpr hpow)
      linarith only [hnon]
    _ ≤ (1 + c) ^ (L * m) := by
      dsimp [r] at hfactor'
      rw [div_pow] at hfactor'
      exact (le_div_iff₀ (pow_pos hb0 _)).mp hfactor'

end MathlibExt.Combinatorics.ConvexPosition3D
