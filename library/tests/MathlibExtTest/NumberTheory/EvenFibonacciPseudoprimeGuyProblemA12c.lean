/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.EvenFibonacciPseudoprimeGuyProblemA12c
import MathlibExt.NumberTheory.OresmeLucasModuloFive

/-! # Regression tests for the nonexistence of even Fibonacci pseudoprimes of the first kind -/

open MetaMathlibExt
open MathlibExt.NumberTheory.EvenFibonacciPseudoprimeGuyProblemA12cWanted

-- The recurrence gives `L₁₀ = 123`, hence residue 3 modulo 5. Check it independently
-- using the weighted Lucas congruence and `2^9 ≡ 2 (mod 5)`.
private theorem lucas_ten_mod_five : lucasNumber 10 ≡ 3 [MOD 5] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have h := (ZMod.natCast_eq_natCast_iff _ _ 5).mpr
    (two_pow_mul_lucasNumber_succ_modEq_five 9)
  have hp : (2 : ZMod 5) ^ 9 = 2 := by decide
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hp] at h
  change (lucasNumber 10 : ZMod 5) = 3
  have h₆ : (6 : ZMod 5) = 1 := by decide
  linear_combination (3 : ZMod 5) * h - (lucasNumber 10 : ZMod 5) * h₆

example : ¬ lucasNumber 10 ≡ 1 [MOD 10] := by
  intro h
  exact (by decide : ¬ (3 ≡ 1 [MOD 5]))
    (lucas_ten_mod_five.symm.trans (h.of_dvd (by decide : 5 ∣ 10)))

example : ¬ existsEvenFibonacciPseudoprime := existsEvenFibonacciPseudoprime_refuted
