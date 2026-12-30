/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeIntervals.PrimePowerLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MetaMathlibExt.PrimeIntervals MetaMathlibExt.Tent

example (N : ℕ) :
    (∑ m ∈ Finset.range N, primeTerm (Real.log (1 + 1 / 4)) (1 / 2)
      (Real.log (1 + 1 / 4)) m) ≤ 3 * Real.log (1 + 1 / 4) ^ 2 * (1 / 4 + 1) / 1 := by
  apply sum_primeTerm_le_of_no_prime (by norm_num) (by norm_num)
    (Real.log_pos (by norm_num)) (by simp) (by ring) le_rfl _ N
  rintro ⟨p, hp, _, h⟩
  have h2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  linarith
