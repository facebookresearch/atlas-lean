/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.FiniteFieldControllablePairCount
import Mathlib.Algebra.Field.ZMod

namespace MathlibExt.Analysis.Control

private abbrev Pairs (K : Type*) [Field K] (n m : ℕ) :=
  {s : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin m) K //
    (reachabilityMatrix s.1 s.2 n).rank = n}

-- The zero-dimensional state space has a unique controllable pair, with any input dimension.
example (K : Type*) [Field K] [Finite K] (m : ℕ) : Nat.card (Pairs K 0 m) = 1 := by
  rw [natCard_controllable_pairs]; simp

-- With no inputs, every state dimension greater than zero has count zero.
example (K : Type*) [Field K] [Finite K] (n : ℕ) : Nat.card (Pairs K (n + 1) 0) = 0 := by
  rw [natCard_controllable_pairs]
  have hz : (∏ i ∈ Finset.range (n + 1), (Nat.card K ^ (0 + i) - 1)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ n)) (by simp)
  rw [hz, mul_zero]

-- Adding a second input changes the binary two-state count from 24 to 168.
example : Nat.card (Pairs (ZMod 2) 2 1) = 24 ∧ Nat.card (Pairs (ZMod 2) 2 2) = 168 := by
  have hq : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  constructor <;> rw [natCard_controllable_pairs, hq] <;> decide

-- Independently enumerate all 64 binary two-state, single-input pairs. Test the determinant
-- of the two columns of the actual reachability matrix, rather than evaluating the count formula.
private def testDet (s : Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 1) (ZMod 2)) :
    ZMod 2 :=
  let R := reachabilityMatrix s.1 s.2 2
  R 0 (0, 0) * R 1 (1, 0) - R 1 (0, 0) * R 0 (1, 0)

example : (Finset.univ.filter fun s => testDet s ≠ 0).card = 24 := by decide +kernel

end MathlibExt.Analysis.Control
