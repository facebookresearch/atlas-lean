/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumOddPrimitiveNondeficientPrimeReciprocalSumGe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The prime reciprocal sum bound at the odd primitive non-deficient number 945 -/

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

-- The odd example 945 has least prime factor 3, surplus 3/16 and reciprocal sum 71/105.
example : Real.log 2 - 25 / (96 * Real.log 3) * (1 + 2 * Real.log (Real.log 3) / Real.log 3)
    + 87 / 1024 ≤ 71 / 105 := by
  have hn : IsPrimitiveNondeficient 945 := by
    unfold IsPrimitiveNondeficient IsNondeficient
    decide +kernel
  have hp : (945 : ℕ).primeFactors = {3, 5, 7} := by decide +kernel
  have hH : abundancySup 945 = 35 / 16 := by norm_num [abundancySup, hp]
  have h := MetaMathlibExt.odd_primitiveNondeficient_primeReciprocalSum_ge 945 ⟨472, rfl⟩ hn
  rw [show (945 : ℕ).minFac = 3 by decide +kernel, hH, hp] at h
  norm_num at h ⊢
  linarith only [h]
