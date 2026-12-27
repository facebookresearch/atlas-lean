/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.CoalitionRecurrence

/-!
# Tests for the coalition recurrence

The listing processes a player of weight three followed by one of weight zero.
The second player changes the size of a coalition without changing its weight.
-/

open CoalitionCounts

namespace MathlibExtTest.ComputerScience.CoalitionRecurrence

private def order : ℕ → Fin 3 := fun t => if t = 0 then 2 else 0

private def weight : Fin 3 → ℕ := fun p => if p = 2 then 3 else 0

private lemma listing : IsPlayerListing 1 order := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    unfold order
    split <;> decide
  · intro s hs
    have h := (Finset.mem_erase.mp hs).1
    by_cases h0 : s = 0
    · exact ⟨1, by decide, h0.symm⟩
    · exact ⟨0, by decide, show (2 : Fin 3) = s by omega⟩
  · intro t u ht hu h
    unfold order at h
    split at h <;> split at h <;> omega

example (a : ℕ → ℕ) : includeExcludeTable a 0 0 0 = 1 ∧
    includeExcludeTable a 0 0 1 = 0 :=
  ⟨(coalitionCount_include_exclude_recurrence.1 a 0 0).1,
    (coalitionCount_include_exclude_recurrence.1 a 0 1).1⟩

-- A heavier second player cannot join the singleton, and a zero-weight player
-- cannot join a coalition of size zero.
example : includeExcludeTable (fun t => if t = 0 then 2 else 3) 2 2 1 = 1 ∧
    includeExcludeTable (fun t => weight (order t)) 2 0 0 = 1 := by
  constructor
  · rw [(coalitionCount_include_exclude_recurrence.1 _ 2 1).2 1]
    rfl
  · rw [(coalitionCount_include_exclude_recurrence.1 _ 0 0).2 1]
    rfl

example : includeExcludeTable (fun t => weight (order t)) 2 3 2 = 1 ∧
    includeExcludeTable (fun t => weight (order t)) 2 3 1 = 1 := by
  constructor
  · rw [(coalitionCount_include_exclude_recurrence.1 _ 3 2).2 1]
    rfl
  · rw [(coalitionCount_include_exclude_recurrence.1 _ 3 1).2 1]
    rfl

example : ((listedPlayers order 1).powerset.filter
    (fun S => S.card = 1 ∧ ∑ s ∈ S, weight s = 3)).card = 1 := by
  rw [← (coalitionCount_include_exclude_recurrence.2.1 3 weight 1 order listing).1 1
    (by decide)]
  rfl

example : coalitionCount weight 1 0 1 = 1 := by
  rw [← (coalitionCount_include_exclude_recurrence.2.1 3 weight 1 order listing).2]
  rfl

example : coalitionCount weight 1 3 2 = 1 := by
  rw [← coalitionCount_include_exclude_recurrence.2.2.2.2.1 3 weight 1 order 3 listing
    3 2 le_rfl]
  rfl

example (F : ℕ → ℕ → ℕ) :
    includeExcludeStep 2 (fun x c => if x ≤ 3 then F x c else 0) 3 2 =
      F 3 2 + F 1 1 := by
  rw [coalitionCount_include_exclude_recurrence.2.2.1 3 2 _ F
    (fun x c hx => ite_eq_left hx) 3 2 le_rfl]
  rfl

private abbrev descending : ℕ → ℕ := fun t => if t = 0 then 4 else if t = 1 then 2 else 1

example : includeExcludeTableTrunc descending 5 3 5 2 = 1 := by
  rw [coalitionCount_include_exclude_recurrence.2.2.2.1 _ 5 3 5 2 le_rfl,
    coalitionCount_include_exclude_recurrence.2.2.2.2.2.1 5 2]
  rfl

example : includeExcludeTable descending 3 6 2 = 1 ∧
    includeExcludeTableTrunc descending 5 3 6 2 = 0 ∧
    includeExcludeTable descending 3 6 1 = 0 :=
  ⟨coalitionCount_include_exclude_recurrence.2.2.2.2.2.1 6 2, rfl,
    coalitionCount_include_exclude_recurrence.2.2.2.2.2.1 6 1⟩

example (i : Fin 3) : coalitionCount (fun _ => 1) i 1 1 = 2 ∧
    coalitionCount (fun _ => 1) i 2 1 = 0 := by
  exact ⟨coalitionCount_include_exclude_recurrence.2.2.2.2.2.2 i 1 1,
    coalitionCount_include_exclude_recurrence.2.2.2.2.2.2 i 2 1⟩

end MathlibExtTest.ComputerScience.CoalitionRecurrence
