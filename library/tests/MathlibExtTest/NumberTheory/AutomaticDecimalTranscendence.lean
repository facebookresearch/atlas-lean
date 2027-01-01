/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Normed
import MathlibExt.NumberTheory.AutomaticDecimalTranscendence
import MathlibExt.NumberTheory.ArtinHasseLacunary

open scoped RatFunc LaurentSeries Polynomial PowerSeries
open MathlibExt.NumberTheory.LoxtonVanDerPoortenLacunaryAMR86Problem0067Wanted

-- The exponents 1, 2, 4, ... give a nonrational root of T² - T + X in characteristic two.
example : Transcendental ℚ (∑' i : ℕ, (10 : ℝ)⁻¹ ^ (2 ^ i : ℕ)) := by
  classical
  let n : ℕ → ℕ := fun i => 2 ^ i
  let f : PowerSeries (ZMod 2) := PowerSeries.mk fun k => if ∃ i : ℕ, k = 2 ^ i then 1 else 0
  have hf : lacunarySeries 2 n = f := by
    ext k
    simp [f, n, lacunarySeries, Set.mem_range, eq_comm]
  have h := PowerSeries.sum_X_pow_prime_pow_not_rational 2
  change f ^ 2 - f = -PowerSeries.X ∧ _ at h
  apply loxtonVanDerPoortenConjecture_holds 2 n (pow_right_strictMono₀ (by decide)) (by decide)
  · rw [hf]
    let P : (RatFunc (ZMod 2))[X] := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C RatFunc.X
    refine ⟨P, ?_, ?_⟩
    · intro he
      have hc := congrArg (fun p : (RatFunc (ZMod 2))[X] => p.coeff 0) he
      simp [P, Polynomial.coeff_X_pow, RatFunc.X_ne_zero] at hc
    · have he := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod 2)) h.1
      rw [map_sub, map_pow, map_neg, HahnSeries.ofPowerSeries_X] at he
      unfold P
      rw [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        RatFunc.coe_X, he, neg_add_cancel]
  · rw [hf]
    exact h.2

-- All positive positions give a rational value, excluded by the nonrationality hypothesis.
example : decimalLacunary (fun i => i + 1) = 1 / 9 := by
  simp only [decimalLacunary, pow_succ, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
