/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTable.UnitSquares

/-! # Tests for the count of units whose square is not `1` -/

open MetaMathlibExt

-- Modulo 8 every odd residue squares to 1, so no unit is counted.
example : ((Finset.range 8).filter fun j => Nat.Coprime j 8 ∧ ¬ j ^ 2 ≡ 1 [MOD 8]).card = 0 := by
  decide

-- Modulo 15 the units are 1, 2, 4, 7, 8, 11, 13, 14 and only 1, 4, 11, 14 square to 1.
example : ((Finset.range 15).filter fun j => Nat.Coprime j 15 ∧ ¬ j ^ 2 ≡ 1 [MOD 15]).card = 4 := by
  decide

-- The formula of the theorem at 15: φ(15) - 2^2 = 4.
example : ((Finset.range 15).filter fun j => Nat.Coprime j 15 ∧ ¬ j ^ 2 ≡ 1 [MOD 15]).card =
    (15 : ℕ).totient - 2 ^ (((15 : ℕ).primeFactors.filter Odd).card +
      min 2 ((15 : ℕ).factorization 2 - 1)) :=
  card_coprime_not_sq_modEq_one 15 (by norm_num)
