/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.PackedMemoryArrayCost
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Boundary cases for packed memory array updates -/

namespace Cslib.Algorithms.Lean.PackedMemoryArray.CostTests

private noncomputable def thresholds : Thresholds where
  lowerLeaf := 1 / 4
  lowerRoot := 1 / 3
  upperRoot := 3 / 4
  lowerLeaf_pos := by norm_num
  lowerLeaf_lt_lowerRoot := by norm_num
  lowerRoot_lt_upperRoot := by norm_num
  upperRoot_lt_one := by norm_num

-- The root is exactly at its upper threshold. It passes the paper's pre-insertion test,
-- but counting the extra key would disqualify it.
private def crowded : PackedMemoryArray ℕ 4 1 :=
  ⟨![some 1, some 2, some 3, some 4, some 5, none, some 6, none], by decide⟩

example : FirstAncestor thresholds crowded 0 0 ∧ ¬ IsRebalanceDepth thresholds crowded 0 0 := by
  have h : crowded.count 0 (ancestor 1 0 0) = 6 := by decide
  constructor
  · refine ⟨by decide, ?_, fun e he he' => by omega⟩
    rw [h]
    norm_num [WithinThresholds, density, capacity, Thresholds.lower, Thresholds.upper,
      AffineMap.lineMap_apply_ring', thresholds]
  · rintro (⟨he, -⟩ | ⟨-, -, ht, -⟩)
    · omega
    · rw [h] at ht
      norm_num [WithinThresholds, density, capacity, Thresholds.upper,
        AffineMap.lineMap_apply_ring', thresholds] at ht

-- Starting with leaf 1 at addresses 12 and 13, visit the left sibling backwards and then
-- the right half forwards. Stopping at the leaf itself reads no siblings.
example : climb 10 2 2 1 0 = ⟨0, [11, 10, 14, 15, 16, 17]⟩ ∧
    climb 10 2 2 1 2 = ⟨0, []⟩ := by decide

-- Drop one of two equal keys. The cleared slot and the gap still get read. The other key
-- is copied twice, first to the compact prefix, then to its final position.
example : Redistribute 10 10 [some 7, none, some 7] [some 7, none, none]
    (some (.delete 7)) ⟨3, [10, 10, 11, 12, 10, 12, 11, 10, 10]⟩ := by
  exact ⟨0, by decide, by decide, by decide⟩

-- A leaf exactly on its lower bound passes, but removing the last element triggers a search.
example : WithinThresholds thresholds 4 1 1 1 ∧ ¬ WithinThresholds thresholds 4 1 1 0 := by
  norm_num [WithinThresholds, density, capacity, Thresholds.lower, Thresholds.upper,
    AffineMap.lineMap_apply_ring', thresholds]

-- The original root is too full. It first passes the test *after* removal at the leaf.
-- The ancestor scan reads address 1 and the remaining key is moved to address 0.
private def pair : PackedMemoryArray ℕ 1 1 := ⟨![some 1, some 2], by decide⟩
private def removed : PackedMemoryArray ℕ 1 1 := ⟨![none, some 2], by decide⟩
private def spread : PackedMemoryArray ℕ 1 1 := ⟨![some 2, none], by decide⟩

example : DeleteAt thresholds 0 pair 1 0 spread ⟨3, [0, 0, 0, 1, 0, 1, 0, 1, 0, 0]⟩ := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hempty : removed.Spaced 1 0 := by
    refine ⟨?_, ?_⟩
    · intro a b hab hb
      change b ≤ 1 at hb
      interval_cases b <;> interval_cases a <;>
        norm_num [removed, capacity, count, occupancy, window, hu]
    · rw [show removed.count 1 0 = 0 by decide]
      simp
  have hspread : spread.Spaced 0 0 := by
    refine ⟨?_, ?_⟩
    · intro a b hab hb
      change b ≤ 2 at hb
      interval_cases b <;> interval_cases a <;>
        norm_num [spread, capacity, count, occupancy, window, hu, Finset.filter_insert,
          Finset.filter_singleton]
    · rw [show spread.count 0 0 = 1 by decide]
      intro t ht
      interval_cases t
      decide
  refine ⟨removed, ⟨1, [0, 0, 0]⟩, ⟨?_, hempty, ⟨0, by decide, by decide, by decide⟩⟩,
    Or.inr ⟨?_, 0, ⟨2, [0, 1, 0, 1, 0, 0]⟩, ⟨by decide, ?_, fun e he he' => by omega⟩,
      ⟨?_, hspread, by decide, by decide⟩, by decide⟩⟩
  · decide
  · rw [show removed.count 1 0 = 0 by decide]
    norm_num [WithinThresholds, density, Thresholds.lower,
      AffineMap.lineMap_apply_ring', thresholds]
  · rw [show removed.count 0 (ancestor 1 0 0) = 1 by decide]
    norm_num [WithinThresholds, density, capacity, Thresholds.lower, Thresholds.upper,
      AffineMap.lineMap_apply_ring', thresholds]
  · intro p hp
    exact False.elim (hp (Finset.mem_Ico.mpr ⟨Nat.zero_le _, p.isLt⟩))

private noncomputable def small : Scheme := ⟨thresholds, 2, by norm_num, 1, id, fun _ => 0⟩

example : small.Rebuild 10 20 ∧ small.Rebuild 10 5 ∧ ¬ small.Rebuild 10 6 := by
  norm_num [Scheme.Rebuild, small]

private noncomputable def initial : State ℕ small :=
  ⟨0, 0, ⟨fun _ => none, by decide⟩⟩

private noncomputable def one : State ℕ small :=
  ⟨9, 1, ⟨fun _ => some 42, by decide⟩⟩

private theorem emptyFresh : initial.Fresh := by
  refine ⟨by decide, ?_, ?_⟩
  · intro a b hab hb
    change b ≤ 0 at hb
    obtain rfl : b = 0 := by omega
    obtain rfl : a = 0 := by omega
    norm_num [occupancy]
  · intro t ht
    rw [show initial.data.count 0 0 = 0 by decide] at ht
    omega

private theorem oneFresh : one.Fresh := by
  refine ⟨by decide, ?_, ?_⟩
  · intro a b hab hb
    change b ≤ 1 at hb
    interval_cases b <;> interval_cases a <;>
      norm_num [one, small, capacity, count, occupancy, window]
  · intro t ht
    rw [show one.data.count 0 0 = 1 by decide] at ht
    interval_cases t
    decide

-- No spare slot is required in the old empty array. The placement, removal and five accesses
-- survive in the round trip's trace, and both updates contribute to the logarithmic sum.
example : Run initial [.insert 42, .delete 42] ⟨2, [9, 9, 9, 9, 9]⟩ 2 := by
  have hi : Step initial (.insert 42) 0 one ⟨1, [9, 9]⟩ := by
    refine ⟨⟨by decide, ?_⟩, Or.inl ⟨Or.inl (by decide), oneFresh, Or.inl (by decide),
      ⟨1, [9, 9]⟩, ⟨0, by decide, by decide, by decide⟩, by decide⟩⟩
    intro p
    exact Fin.elim0 p
  have hd : Step one (.delete 42) 0 initial ⟨1, [9, 9, 9]⟩ := by
    exact ⟨⟨by decide, by decide⟩, Or.inl ⟨Or.inl (by decide), emptyFresh, Or.inr (by decide),
      ⟨1, [9, 9]⟩, ⟨0, by decide, by decide, by decide⟩, by decide⟩⟩
  exact Run.next (Run.next (Run.start emptyFresh) hi) hd

end Cslib.Algorithms.Lean.PackedMemoryArray.CostTests
