/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Apery.Integrality
import MathlibExt.NumberTheory.Apery.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Apery

example : Nat.aperyNumber = MetaMathlibExt.binomialPowerSeq 2 2 := rfl

example {n : ℕ} (hn : 0 < n) :
    (n : ℤ) ∣ ∑ d ∈ Nat.divisors n, (⇑ArithmeticFunction.moebius d) *
      (Nat.aperyNumber (n / d) : ℤ) :=
  MetaMathlibExt.binomialPowerSeq_dold_congruences 2 2 (by decide) n hn

example : List.map Nat.aperyNumber (List.range 5) = [1, 5, 73, 1445, 33001] := by decide

example : a 2 = 73 := by
  rw [a_eq_natCast]
  exact_mod_cast (show Nat.aperyNumber 2 = 73 by decide)

example : b 0 = 0 := b_zero

example : b 2 = 351 / 4 := by
  have h := b_recurrence (n := 1) (by decide)
  norm_num [recurrenceCoeff, b_one, b_zero] at h
  linarith

example : ∃ z : ℤ,
    2 * (Nat.lcmUpto 2 : ℝ) ^ 3 * b 2 = (z : ℝ) := b_integral 2
