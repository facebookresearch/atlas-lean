/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.RankSquareCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Field.ZMod

namespace Matrix

open MathlibExt

private noncomputable abbrev count (n r s : ℕ) :=
  Nat.card {A : Matrix (Fin n) (Fin n) (ZMod 2) // A.rank = r ∧ (A ^ 2).rank = s}

private theorem binary (n r s : ℕ) : count n r s =
    if s ≤ r ∧ r ≤ n ∧ 2 * r ≤ n + s then
      gaussBinom 2 n r * gaussBinom 2 r s * gaussBinom 2 (n - r) (r - s) *
        2 ^ (s * ((n - r) - (r - s))) * ∏ i : Fin r, (2 ^ r - 2 ^ (i : ℕ))
    else 0 := by
  rw [count, natCard_rank_square_rank, card_GL_field,
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]

-- Nonzero matrices of rank one in dimension two: three square to zero, six preserve rank.
example : count 2 1 0 = 3 ∧ count 2 1 1 = 6 := by
  rw [binary, binary]; decide

-- Here 2r>n. Subtracting 2r from n before adding s would give the wrong stable-rank count.
example : count 3 2 0 = 0 ∧ count 3 2 1 = 126 ∧ count 3 2 2 = 168 := by
  rw [binary, binary, binary]; decide

example : count 0 0 0 = 1 ∧ count 3 4 2 = 0 ∧ count 3 1 2 = 0 := by
  rw [binary, binary, binary]; decide

end Matrix
