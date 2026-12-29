/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.PrimeStrip
public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.GridSandwich

/-!
# Fractional parts at prime arguments

On a strip with the stated scales use a grid with `⌈L^16⌉` nodes
and tolerance `L^(-4)`. Count the fractional parts of `X²/p` at
or above any fixed threshold in the closed unit interval.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

variable {X L : ℝ} {s : Finset ℕ} {R : ℕ}

private lemma grid_size (hl : 42 ≤ L) :
    L ^ 16 ≤ (⌈L ^ 16⌉₊ : ℝ) ∧ (⌈L ^ 16⌉₊ : ℝ) ≤ L ^ 17 := by
  have h : 1 ≤ L := by linarith
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans ?_⟩
  rw [pow_succ L 16]
  nlinarith [one_le_pow₀ h (n := 16)]

private lemma prime_sums (a : Scale X L R) (hs : Strip X L s) :
    SmallSums (s.filter Nat.Prime) (fun p => Int.fract (X ^ 2 / p)) ⌈L ^ 16⌉₊
      (4 * X / L ^ 80) := by
  intro k hk hkJ
  have hL := a.low
  have hkR : (k : ℝ) ≤ R :=
    (Nat.lt_ceil.mp hkJ).le.trans
      ((pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 16 ≤ 200)).trans a.width)
  refine le_trans (le_of_eq (congrArg norm ?_)) (a.primes hs (by exact_mod_cast hk) hkR)
  refine sum_congr rfl fun p _ => ?_
  dsimp only
  rw [Int.fract, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, ← mul_div_assoc]
  have he : 𝐞 (-(k * (⌊X ^ 2 / p⌋ : ℝ))) = 1 := by
    rw [fourierChar_apply']
    simpa using Circle.exp_two_pi_mul_int (-(k * ⌊X ^ 2 / p⌋) : ℤ)
  rw [he, mul_one]

private lemma grid_error {J : ℕ} (hL : 42 ≤ L) (hj : L ^ 16 ≤ (J : ℝ)) :
    2 * (1 / L ^ 4) + 1 / J + (1 / (1 / L ^ 4)) ^ 2 / J ≤ 4 / L ^ 4 := by
  have hl : 1 ≤ L := by linarith
  have h₀ : 0 < L := by linarith
  have hu : 1 / (J : ℝ) ≤ 1 / L ^ 4 := by
    gcongr
    exact (pow_le_pow_right₀ hl (by decide : 4 ≤ 16)).trans hj
  rw [one_div_one_div, ← pow_mul]
  have ht : L ^ (4 * 2) / J ≤ 1 / L ^ 4 := by
    have hj' := lt_of_lt_of_le (by positivity) hj
    rw [div_le_div_iff₀ hj' (by positivity), one_mul, ← pow_add]
    exact (pow_le_pow_right₀ hl (by decide : 4 * 2 + 4 ≤ 16)).trans hj
  rw [show 4 / L ^ 4 = 4 * (1 / L ^ 4) by ring]
  linarith

/-- For every threshold `c ∈ [0,1]` in a strip with the given scales,
the number of primes with `{X²/p} ≥ c` differs from `1-c` times the
number of primes by at most `4/L^4` times that count plus `X/L^50`.
The bound includes ties and uses `SmallSums.discrepancy`. -/
theorem Scale.arc (a : Scale X L R) (hs : Strip X L s)
    {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    |(((s.filter Nat.Prime).filter (fun (p : ℕ) => c ≤ Int.fract (X ^ 2 / p))).card : ℝ) -
      (1 - c) * (s.filter Nat.Prime).card| ≤
      4 / L ^ 4 * (s.filter Nat.Prime).card + X / L ^ 50 := by
  have hL := a.low
  have hl : 1 ≤ L := by linarith
  have hx := hl.trans (a.le_width.trans a.width_le)
  have h₀ : 0 < L := by linarith
  obtain ⟨hj, hj'⟩ := grid_size hL
  have hj₀ := lt_of_lt_of_le (by positivity) hj
  refine ((prime_sums a hs).discrepancy (by positivity)
    (fun _ _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) hj₀
    (by positivity : 0 < 1 / L ^ 4) hc).trans ?_
  refine add_le_add (mul_le_mul_of_nonneg_right (grid_error hL hj) (by positivity)) ?_
  calc
    _ ≤ L ^ 17 * (L ^ 13 * X / L ^ 80) := by
      have ht : 4 ≤ L ^ 13 := (show 4 ≤ L by linarith).trans (le_self_pow₀ hl (by decide))
      gcongr
    _ = X / L ^ 50 := by field_simp

end MathlibExt.NumberTheory.QuotientPrimeStrip
