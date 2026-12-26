/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.RandomizedMarkingMisses

/-!
# Expected misses of randomized marking paging: tests

The expected number of misses of the empty sequence is zero, a first request is a miss that
loads its page, a repeated request is a hit, and with no cache slot every request is a miss.
-/

namespace CSLibExtTest.Algorithms.Lean.Online.RandomizedMarkingMisses

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.MarkingPaging
  Cslib.Algorithms.Lean.Online.RandomizedMarkingPaging
open scoped ENNReal

-- The expectation of a function under a point mass is its value at the point.
private theorem tsum_pure_mul {β : Type*} (x : β) (f : β → ℝ≥0∞) :
    ∑' o, PMF.pure x o * f o = f x := by
  classical
  rw [tsum_eq_single x (fun o ho => by simp [PMF.pure_apply, ho])]
  simp [PMF.pure_apply]

example (s : MarkState ℕ 2) : expectedMisses s [] = 0 :=
  expectedMisses_nil s

-- From the empty state with two cache slots, the first request misses and loads its page.
example : expectedMisses (MarkState.empty : MarkState ℕ 2) [7] = 1 := by
  rw [expectedMisses_cons, randomizedMarkStep_of_room _ (by simp [MarkState.empty])
    (by simp [MarkState.empty]), tsum_pure_mul, expectedMisses_nil]
  simp

-- Requesting the same page twice costs one expected miss: the second request is a hit.
example : expectedMisses (MarkState.empty : MarkState ℕ 2) [7, 7] = 1 := by
  rw [expectedMisses_cons, randomizedMarkStep_of_room _ (by simp [MarkState.empty])
    (by simp [MarkState.empty]), tsum_pure_mul]
  have hmem : 7 ∈ (markStep EvictionRule.last (MarkState.empty : MarkState ℕ 2) 7).cache.1 := by
    simp [markStep, MarkState.empty]
  rw [expectedMisses_cons, randomizedMarkStep_of_hit _ hmem, tsum_pure_mul, expectedMisses_nil]
  simp

-- With no cache slot, the expected number of misses is the length of the request sequence.
example (s : MarkState ℕ 0) (σ : List ℕ) : expectedMisses s σ = σ.length := by
  induction σ generalizing s with
  | nil => rw [expectedMisses_nil, List.length_nil, Nat.cast_zero]
  | cons p σ ih =>
    rw [expectedMisses_cons, randomizedMarkStep_of_zero, tsum_pure_mul, ih]
    simp [add_comm]

end CSLibExtTest.Algorithms.Lean.Online.RandomizedMarkingMisses
