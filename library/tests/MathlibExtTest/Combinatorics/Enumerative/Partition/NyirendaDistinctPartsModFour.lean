/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.Partition.NyirendaDistinctPartsModFour

/-! Regression tests for Nyirenda's identity for distinct parts modulo a multiple of four. -/

namespace MetaMathlibExt

-- `r = 1`, `n = 3 = 1 * (2 * 1 * 1 + 1)`: the partitions `{3}` and `{1, 2}`, but `2 % 4` is not
-- allowed, so only `{3}` counts, with sign `-1`.
example : ∑ p ∈ (Nat.Partition.distincts 3).filter (fun p => ∀ a ∈ p.parts,
    a % (4 * 1) = 0 ∨ a % (4 * 1) = 2 * 1 + 1 ∨ a % (4 * 1) = 2 * 1 - 1),
    (-1 : ℤ) ^ p.parts.card = (-1) ^ 1 :=
  (sum_distincts_mod_four_mul_neg_one_pow_card 1 3 le_rfl).1 1 (Or.inl (by decide))

example : ∑ p ∈ (Nat.Partition.distincts 2).filter (fun p => ∀ a ∈ p.parts,
    a % (4 * 1) = 0 ∨ a % (4 * 1) = 2 * 1 + 1 ∨ a % (4 * 1) = 2 * 1 - 1),
    (-1 : ℤ) ^ p.parts.card = 0 :=
  (sum_distincts_mod_four_mul_neg_one_pow_card 1 2 le_rfl).2 fun j => by
    have hj : 3 ≤ j → 2 < j * (2 * 1 * j - 1) ∧ 2 < j * (2 * 1 * j + 1) := fun h3 =>
      ⟨lt_of_lt_of_le (by omega) (Nat.mul_le_mul h3 (by omega : 3 ≤ 2 * 1 * j - 1)),
        lt_of_lt_of_le (by omega) (Nat.mul_le_mul h3 (by omega : 3 ≤ 2 * 1 * j + 1))⟩
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> omega
    · have := hj h
      omega

end MetaMathlibExt
