/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitDivisorCountSumAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Tests for the average order of the square-splitting divisor function. -/

namespace MathlibExtTest.NumberTheory.SquareSplittingConvolutionSquareSplitDivisorCountSumAsymptotic

open Asymptotics Filter MetaMathlibExt

/-- Along the integers `N → ∞`, the error term is `O(√N (log N)^3)`. -/
example :
    let Aτ : ℝ := ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) + 1) ^ 2)
    let Bτ : ℝ := 6 * ∑' p : Nat.Primes, Real.log (p : ℕ) /
      ((((p : ℕ) : ℝ) - 1) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) + 2))
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ((squareSplitDivisors n).card : ℝ) -
        (Aτ * N * Real.log N + Aτ * (2 * Real.eulerMascheroniConstant - 1 - Bτ -
          2 * (deriv riemannZeta 2 / riemannZeta 2).re) * N))
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ^ 3 := by
  intro Aτ Bτ
  have h := squareSplitDivisorCount_sum_asymptotic
  dsimp only at h
  simpa only [Function.comp_def, Nat.floor_natCast] using
    h.comp_tendsto tendsto_natCast_atTop_atTop

/-- An explicit eventual bound: the error is at most `C √x (log x)^3` for all large `x`. -/
example :
    let Aτ : ℝ := ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) + 1) ^ 2)
    let Bτ : ℝ := 6 * ∑' p : Nat.Primes, Real.log (p : ℕ) /
      ((((p : ℕ) : ℝ) - 1) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) + 2))
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((squareSplitDivisors n).card : ℝ) -
        (Aτ * x * Real.log x + Aτ * (2 * Real.eulerMascheroniConstant - 1 - Bτ -
          2 * (deriv riemannZeta 2 / riemannZeta 2).re) * x)| ≤
        C * (Real.sqrt x * Real.log x ^ 3) := by
  intro Aτ Bτ
  have h := squareSplitDivisorCount_sum_asymptotic
  dsimp only at h
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, (hC.and (eventually_ge_atTop 1)).mono fun x hx => ?_⟩
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx.2
  have hpos : 0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ 3 :=
    mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _) (pow_nonneg hl 3)
  have h1 := hx.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos, ← Real.sqrt_eq_rpow] at h1
  exact h1

/-- Consequently `∑_{n ≤ x} τ⋆(n) = A_τ x log x + A_τ (2γ - 1 - B_τ - c) x + o(x)`. -/
example :
    let Aτ : ℝ := ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) + 1) ^ 2)
    let Bτ : ℝ := 6 * ∑' p : Nat.Primes, Real.log (p : ℕ) /
      ((((p : ℕ) : ℝ) - 1) * (((p : ℕ) : ℝ) + 1) * (((p : ℕ) : ℝ) + 2))
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((squareSplitDivisors n).card : ℝ) -
        (Aτ * x * Real.log x + Aτ * (2 * Real.eulerMascheroniConstant - 1 - Bτ -
          2 * (deriv riemannZeta 2 / riemannZeta 2).re) * x))
      =o[atTop] fun x => x := by
  intro Aτ Bτ
  have h := squareSplitDivisorCount_sum_asymptotic
  dsimp only at h
  refine h.trans_isLittleO ?_
  have h1 : (fun x : ℝ => Real.log x ^ 3) =o[atTop] fun x => x ^ (1 / 2 : ℝ) := by
    refine (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0 : ℝ) < 1 / 2)).congr'
      ?_ EventuallyEq.rfl
    filter_upwards with x
    exact Real.rpow_ofNat _ 3
  have h2 := (isBigO_refl (fun x : ℝ => x ^ (1 / 2 : ℝ)) atTop).mul_isLittleO h1
  refine h2.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← Real.rpow_add hx]
  norm_num

end MathlibExtTest.NumberTheory.SquareSplittingConvolutionSquareSplitDivisorCountSumAsymptotic
