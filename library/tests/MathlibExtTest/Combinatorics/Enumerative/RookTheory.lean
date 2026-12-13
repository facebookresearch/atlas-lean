/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RookTheory
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open RookTheory Finset Polynomial

-- Even when there are no rows, the empty placement and the empty permutation each count once.
example : rookNumber (∅ : Finset (Fin 0 × Fin 0)) 0 = 1 := by decide
example : hitNumber (∅ : Finset (Fin 0 × Fin 0)) 0 = 1 := by decide

-- The diagonal is an example with nonnested row supports, rather than a Ferrers board.
private def diagonal : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}

example : rookNumber diagonal 2 = 3 := by decide

-- Avoiding the diagonal counts derangements.
example : hitNumber diagonal 0 = 2 := by
  have h := hitNumber_zero_eq_sum diagonal
  have h0 : rookNumber diagonal 0 = 1 := by decide
  have h1 : rookNumber diagonal 1 = 3 := by decide
  have h2 : rookNumber diagonal 2 = 3 := by decide
  have h3 : rookNumber diagonal 3 = 1 := by decide
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero] at h
  exact_mod_cast h.trans (by rw [h0, h1, h2, h3]; decide : _ = (2 : ℤ))

-- With two cells sharing a row, no permutation can hit both.
private def oneRow : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}

example : rookNumber oneRow 2 = 0 := by decide
example : hitNumber oneRow 2 = 0 := by decide

-- The full hit polynomial agrees with the rook expansion, not only at zero.
example : ∑ j ∈ range 3, (hitNumber oneRow j : ℤ[X]) * X ^ j = 2 * X := by
  rw [hitPolynomial_eq_sum_rookNumber, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero]
  have h0 : rookNumber oneRow 0 = 1 := by decide
  have h1 : rookNumber oneRow 1 = 2 := by decide
  have h2 : rookNumber oneRow 2 = 0 := by decide
  rw [h0, h1, h2]
  norm_num [Nat.factorial]
  ring
