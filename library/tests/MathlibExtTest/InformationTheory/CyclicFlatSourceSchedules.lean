/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CyclicFlatSourceSchedules
import Mathlib.Tactic

/-! # Rounding quotas and impossible binary schedules

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §6.1.2, Lemma 6.10, pp. 173–174, allows mixtures with real weights. The finite denominator and quota examples below concern the uniform-phase variant. -/

open Finset InformationTheory.CyclicFlatSourceSchedules
namespace CyclicFlatSourceSchedulesTest

private def a : Fin 3 → ℕ := ![2,3,1]
private theorem total : ∑ i, a i = 2 * 3 := by decide +kernel
private theorem cap : ∀ i, a i ≤ 3 := by decide +kernel

-- The repeated subset in the first two phases is essential: uniform phases need not
-- produce a uniform choice among DISTINCT subsets. Phase two wraps to the last letter.
example : row a total 0 = {0,1} ∧ row a total 1 = {0,1} ∧ row a total 2 = {1,2} := by
  have test (s i : Fin 3) := phase a total s i
  constructor
  · ext i; rw [test]; fin_cases i <;> decide +kernel
  constructor
  · ext i; rw [test]; fin_cases i <;> decide +kernel
  · ext i; rw [test]; fin_cases i <;> decide +kernel

-- Reducing all counts by their common factor leaves the least positive phase count three.
-- No fixed finite fair-bit width can give this exact source via uniform two-subsets.
example : period (n := 3) (![4,6,2] : Fin 3 → ℕ) 6 = 3 := by decide +kernel
example (w : ℕ) : ¬∃ A, Represents a 3 2 (2^w) A := by
  rw [feasible a (by decide) total cap]; change ¬ 3 ∣ 2^w
  exact fun h ↦ (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

example (s : Fin 3) : ((row a total s).filter (· < (2 : Fin 3))).card =
    if s.val < 2 then 2 else 1 := by
  rw [prefix_quota _ _ cap]; fin_cases s <;> decide +kernel

end CyclicFlatSourceSchedulesTest
