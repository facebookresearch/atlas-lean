/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WeightedDirichletConvolutionKFreeDivisorSumAsymptotic
import Mathlib.Tactic.NormNum

/-!
# Divisor sums over k-free integers

The examples specialize the unconditional estimate to cube-free integers and the conditional
estimate to fifth-power-free integers.
-/

namespace MathlibExtTest.NumberTheory.WeightedDirichletConvolutionKFreeDivisorSumAsymptotic

open Asymptotics Filter MetaMathlibExt

example (ε : ℝ) (hε : 0 < ε) :
    ∃ β : ℝ,
      (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (bFreeIndicator (fun _ => 3) n : ℝ) * n.divisors.card) -
          (∏' p : Nat.Primes, (1 - 4 / (p : ℝ) ^ 3 + 3 / (p : ℝ) ^ 4)) *
            x * Real.log x - β * x) =O[atTop] fun x => x ^ (1 / 3 + ε) := by
  obtain ⟨β, h, -⟩ := kFree_divisor_sum_asymptotic (k := 3) (by decide)
  have ht : (3 : ℝ) + 1 = 4 := by norm_num
  exact ⟨β, by simpa [ht] using h le_rfl ε hε⟩

example
    (h : (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)) - x * Real.log x -
      (2 * Real.eulerMascheroniConstant - 1) * x) =O[atTop] fun x => x ^ (3 / 10 : ℝ)) :
    ∃ β : ℝ,
      (fun x : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (bFreeIndicator (fun _ => 5) n : ℝ) * n.divisors.card) -
          (∏' p : Nat.Primes, (1 - 6 / (p : ℝ) ^ 5 + 5 / (p : ℝ) ^ 6)) *
            x * Real.log x - β * x) =O[atTop] fun x => x ^ (2 / 5 : ℝ) := by
  obtain ⟨β, -, hβ⟩ := kFree_divisor_sum_asymptotic (k := 5) (by decide)
  refine ⟨β, ?_⟩
  have hpow : (3 / 10 : ℝ) + 1 / 10 = 2 / 5 := by norm_num
  have ht : (5 : ℝ) + 1 = 6 := by norm_num
  have hb := hβ (by decide) (3 / 10) (by norm_num) h (1 / 10) (by norm_num)
  rw [hpow] at hb
  simpa [ht] using hb

end MathlibExtTest.NumberTheory.WeightedDirichletConvolutionKFreeDivisorSumAsymptotic
