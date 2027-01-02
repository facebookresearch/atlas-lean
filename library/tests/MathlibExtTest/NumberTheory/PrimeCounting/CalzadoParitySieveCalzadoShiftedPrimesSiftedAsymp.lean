/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.PrimeCounting.CalzadoParitySieveCalzadoShiftedPrimesSiftedAsymp

/-!
# Tests for the order of magnitude of the sifted shifted primes
-/

open Filter Topology

namespace MathlibExtTest.NumberTheory.PrimeCounting

namespace CalzadoParitySieveCalzadoShiftedPrimesSiftedAsymp

-- The positive shift `a = 2` (the twin prime shift), along natural cutoffs.
open Classical in
example : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ < C₂ ∧ ∀ᶠ N : ℕ in atTop,
    C₁ * N / Real.log N ^ 2 < (((Finset.range (N + 1)).filter (fun n : ℕ => n.Prime ∧
      ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) + 2)).card : ℝ) ∧
    (((Finset.range (N + 1)).filter (fun n : ℕ => n.Prime ∧
      ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) + 2)).card : ℝ)
      < C₂ * N / Real.log N ^ 2 := by
  obtain ⟨C₁, C₂, h₁, h₁₂, h⟩ :=
    MetaMathlibExt.calzado_shifted_primes_sifted_asymp 2 even_two (by norm_num)
  refine ⟨C₁, C₂, h₁, h₁₂, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  simpa only [Nat.floor_natCast] using hN

-- A negative shift: the lower bound makes the count for `a = -4` unbounded.
open Classical in
example : Tendsto (fun x : ℝ => ((((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
    ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) + -4)).card : ℝ)))
    atTop atTop := by
  obtain ⟨C₁, C₂, h₁, -, h⟩ :=
    MetaMathlibExt.calzado_shifted_primes_sifted_asymp (-4) ⟨-2, by norm_num⟩ (by norm_num)
  have hsq : Tendsto (fun x : ℝ => C₁ * x ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop h₁
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound one_pos
  refine tendsto_atTop_mono' atTop ?_ hsq
  filter_upwards [h, ho, eventually_gt_atTop (1 : ℝ)] with x hx hox hx1
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), Real.norm_of_nonneg
    (Real.rpow_nonneg hx0.le _), one_mul, show Real.log x ^ (2 : ℝ) = Real.log x ^ 2 by
      exact_mod_cast Real.rpow_natCast _ 2] at hox
  refine le_trans ?_ hx.1.le
  rw [le_div_iff₀ (by positivity), mul_assoc]
  gcongr
  calc x ^ ((1 : ℝ) / 2) * Real.log x ^ 2 ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := by gcongr
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

-- The upper bound shows that the sifted primes for `a = 6` have density zero among the primes:
-- the count times `log x / x` tends to zero.
open Classical in
example : Tendsto (fun x : ℝ => ((((Finset.range (⌊x⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
    ∀ q : ℕ, q.Prime → (q : ℝ) < x ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) + 6)).card : ℝ) *
      Real.log x / x)) atTop (𝓝 0) := by
  obtain ⟨C₁, C₂, h₁, h₁₂, h⟩ :=
    MetaMathlibExt.calzado_shifted_primes_sifted_asymp 6 ⟨3, by norm_num⟩ (by norm_num)
  have hC : Tendsto (fun x : ℝ => C₂ / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos hx
    positivity
  · filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos hx1
    rw [div_le_div_iff₀ hx0 hl]
    have h2 := hx.2
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith

-- The cutoff is strict: at `x = 3^5` the prime `7` counts for `a = 2` although `3 ∣ 7 + 2`.
open Classical in
example : 7 ∈ (Finset.range (⌊(243 : ℝ)⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧
    ∀ q : ℕ, q.Prime → (q : ℝ) < (243 : ℝ) ^ ((1 : ℝ) / 5) → ¬ (q : ℤ) ∣ (n : ℤ) + 2) := by
  refine Finset.mem_filter.mpr ⟨?_, by norm_num, ?_⟩
  · rw [Finset.mem_range]
    norm_num
  intro q hp hq
  rw [show (243 : ℝ) = (3 : ℝ) ^ (5 : ℕ) by norm_num,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3)] at hq
  norm_num at hq
  have hlt : q < 3 := by exact_mod_cast hq
  have : q = 2 := by have := hp.two_le; omega
  subst q
  decide

end CalzadoParitySieveCalzadoShiftedPrimesSiftedAsymp

end MathlibExtTest.NumberTheory.PrimeCounting
