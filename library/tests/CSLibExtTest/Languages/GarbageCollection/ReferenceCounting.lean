/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.GarbageCollection.ReferenceCounting

/-!
# Tests for reference counting

A rootless heap contains a chain `0 → 1` and a self-loop `2 → 2`. The chain can be reclaimed
in order, but the loop survives. We also check safety along a root edge and a two-cell cycle.
-/

namespace Cslib.GarbageCollection.ReferenceCountingTests

open Cslib.IMP Relation

private def heap : HeapGraph Nat where
  cells := {0, 1, 2}
  graph.Adj u v := (u.val = 0 ∧ v.val = 1) ∨ (u.val = 2 ∧ v.val = 2)
  roots := ∅

private abbrev Cell := {a // a ∈ heap.cells}

private def a : Cell := ⟨0, by decide⟩
private def b : Cell := ⟨1, by decide⟩
private def c : Cell := ⟨2, by decide⟩

private theorem count_a : referenceCount heap Set.univ a = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [referenceCount_pos_iff]
  rintro (hr | ⟨u, _, huv⟩)
  · exact Set.notMem_empty _ hr
  · rcases huv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

private theorem count_b_after : referenceCount heap (Set.univ \ {a}) b = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [referenceCount_pos_iff]
  rintro (hr | ⟨u, hu, huv⟩)
  · exact Set.notMem_empty _ hr
  · rcases huv with ⟨h, _⟩ | ⟨_, h⟩
    · exact hu.2 (Subtype.ext h : u = a)
    · cases h

-- The first removal really does unblock the second.
example : referenceCount heap Set.univ b = 1 := by
  rw [← referenceCount_remove_of_adj heap (Set.mem_univ a) (show heap.graph.Adj a b from
    Or.inl ⟨rfl, rfl⟩), count_b_after]

example : ReflTransGen (ReferenceStep heap) Set.univ ((Set.univ \ {a}) \ {b}) := by
  have hab : b ≠ a := by decide
  exact .tail (.single ⟨a, Set.mem_univ _, count_a, rfl⟩)
    ⟨b, ⟨Set.mem_univ _, hab⟩, count_b_after, rfl⟩

example {s : Set Cell} (run : ReflTransGen (ReferenceStep heap) Set.univ s) :
    c ∈ s ∧ 0 < referenceCount heap s c := by
  apply (reference_counting heap run).2 c
  refine ⟨?_, .single (Or.inr ⟨rfl, rfl⟩)⟩
  intro h
  obtain ⟨r, hr, _⟩ := HeapGraph.reachable_iff.mp h
  exact Set.notMem_empty r hr

variable {Addr : Type*} (H : HeapGraph Addr) {s : Set ↥H.cells}
    (run : ReflTransGen (ReferenceStep H) Set.univ s) {u v : ↥H.cells}

include run in
example (hr : u ∈ H.roots) (huv : H.graph.Adj u v) : u ∈ s ∧ v ∈ s := by
  have safe := (reference_counting H run).1
  exact ⟨(safe u (HeapGraph.reachable_iff.mpr ⟨u, hr, .refl⟩)).1,
    (safe v (HeapGraph.reachable_iff.mpr ⟨u, hr, .single huv⟩)).1⟩

include run in
example (hu : ¬ H.Reachable u) (huv : H.graph.Adj u v) (hvu : H.graph.Adj v u) :
    u ∈ s ∧ 0 < referenceCount H s u :=
  (reference_counting H run).2 u ⟨hu, .tail (.single huv) hvu⟩

end Cslib.GarbageCollection.ReferenceCountingTests
