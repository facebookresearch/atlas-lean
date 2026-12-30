/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.NoncrossingNonnestingComponents
import Mathlib.Data.Fintype.Perm

/-! # Counting all components, including decomposable objects -/

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

-- At four vertices both forbidden patterns matter. The count is for the entire class,
-- not only its indecomposable members.
example : Nat.card {P : Finpartition (Finset.univ : Finset (Fin 4)) // IsNoncrossingNonnesting P} =
    13 := by
  obtain ⟨e⟩ := ncnn_equiv_avoid_321_3412 4 (by decide)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

-- The eight-point example after Corollary 1 has component lengths 4, 1 and 3.
-- The labels below identify the partition blocks; the permutation is in zero-based notation.
private def labels : Fin 8 → Fin 8 := ![0, 0, 2, 0, 4, 5, 6, 5]
private def values : Fin 8 → Fin 8 := ![1, 3, 0, 2, 4, 7, 5, 6]

example : ∀ k : Fin 8, 0 < k.val →
    (IntervalComponents.cut (fun i j => labels i = labels j) k.val ↔ k.val = 4 ∨ k.val = 5) ∧
    (IntervalComponents.cut (fun i j => values i = j) k.val ↔ k.val = 4 ∨ k.val = 5) := by
  unfold IntervalComponents.cut
  decide

-- Identical cut positions alone would not certify membership in either avoidance class.
-- Check the two obstruction predicates on the actual labels of the example.
example : IntervalComponents.partGood (fun i j => labels i = labels j) := by
  refine ⟨(Setoid.ker labels).iseqv, ?_⟩
  unfold IntervalComponents.partBad IntervalComponents.adjacent
  decide +kernel

example : (∀ i j k : Fin 8, i < j → j < k → ¬ (values k < values j ∧ values j < values i)) ∧
    (∀ i j k l : Fin 8, i < j → j < k → k < l →
      ¬ (values k < values l ∧ values l < values i ∧ values i < values j)) := by
  constructor <;> decide +kernel
