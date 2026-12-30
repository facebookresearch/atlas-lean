/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SemigroupPrimes.RoughPhase

/-! # Character sums over a common period and bounds for shorter intervals -/

open Finset MetaMathlibExt.SemigroupPrimes

example {q N : ℕ} [NeZero q] {ψ : AddChar (ZMod q) ℂ} (hψ : ψ.IsPrimitive)
    (r : ℝ) (h : primeProduct r * q ∣ N) :
    ‖∑ n ∈ sifted r N, ψ n‖ ≤ N * (density (primes r) recip * penalty q) := by
  rw [full_period hψ h, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (full_coefficient_bound _ (NeZero.ne q)) (by positivity)

example {q N : ℕ} [NeZero q] {r s : ℝ} (hr : 2 ≤ r) (hrs : r ≤ s) (a : ZMod q) :
    ((fiber (sifted s N) a).card : ℝ) ≤
      N * (countConstant / r * penalty q) + Real.exp (4 * r) := by
  refine le_trans ?_ (sifted_class hr N a)
  apply Nat.cast_le.mpr
  refine card_le_card (fiber_mono ?_ _)
  intro n hn
  obtain ⟨h, he⟩ := mem_sifted.mp hn
  exact mem_sifted.mpr ⟨h, he.of_le (Nat.floor_mono (Real.exp_le_exp.mpr hrs))⟩
