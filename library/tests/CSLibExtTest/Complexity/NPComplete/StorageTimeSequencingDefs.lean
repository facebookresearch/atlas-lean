/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StorageTimeSequencingDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : StorageTimeSequencingInstance) :
    storageTimeSequencingDec (bitEncode i) = true ↔
      WellFormed i ∧ StorageTimeSequencingFeasible i := by
  simp [storageTimeSequencingDec, bitDecode_bitEncode]

/-- Two unit tasks and one arc `0 → 1` of weight `1`; bound `K`. -/
private abbrev arc (K : ℕ) : StorageTimeSequencingInstance := ([1, 1], [(0, 1, 1)], K)

/-- The order `0, 1` obeys the arc and stores weight `1` over both tasks: product `2`. -/
private theorem arc_two_feasible : StorageTimeSequencingFeasible (arc 2) :=
  ⟨[0, 1], List.Perm.refl _, by decide, by decide⟩

/-- The only orders are `0, 1`, with product `2`, and `1, 0`, which breaks the arc. -/
private theorem arc_one_infeasible : ¬ StorageTimeSequencingFeasible (arc 1) := by
  rintro ⟨perm, hp, hprec, hK⟩
  have hlen : perm.length = 2 := by simpa using hp.length_eq
  rcases perm with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hlen
  have ha : a < 2 := by simpa using hp.mem_iff.mp (by simp : a ∈ [a, b])
  have hb : b < 2 := by simpa using hp.mem_iff.mp (by simp : b ∈ [a, b])
  have hab : a ≠ b := by simpa using hp.nodup_iff.mpr List.nodup_range
  have hpr := hprec (0, 1, 1) (by simp)
  interval_cases a <;> interval_cases b
  · exact hab rfl
  · exact absurd hK (by decide)
  · exact absurd hpr (by decide)
  · exact hab rfl

/-- `arc K` is well-formed for positive `K`: the single arc makes the digraph acyclic. -/
private theorem arc_wellFormed {K : ℕ} (hK : 0 < K) : WellFormed (arc K) := by
  refine ⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, fun v h => ?_, hK⟩
  have hv : ∀ u w, (Graph (arc K)).Adj u w → (u : ℕ) = 0 ∧ (w : ℕ) = 1 := by
    rintro u w ⟨e, he, h1, h2⟩
    simp only [List.mem_singleton] at he
    subst he
    dsimp only at h1 h2
    omega
  have hpath : ∀ u w, Relation.TransGen (Graph (arc K)).Adj u w →
      (u : ℕ) = 0 ∧ (w : ℕ) = 1 := by
    intro u w huw
    induction huw with
    | single h => exact hv _ _ h
    | tail _ h ih => exact ⟨ih.1, (hv _ _ h).2⟩
  have := hpath v v h
  omega

/-- The decision problem accepts the encoding of `arc 2`. -/
example : storageTimeSequencingDec (bitEncode (arc 2)) = true := by
  simp [storageTimeSequencingDec, bitDecode_bitEncode, arc_wellFormed, arc_two_feasible]

/-- It rejects the encoding of the well-formed instance `arc 1`. -/
example : WellFormed (arc 1) ∧ storageTimeSequencingDec (bitEncode (arc 1)) = false := by
  refine ⟨arc_wellFormed (by decide), ?_⟩
  simp [storageTimeSequencingDec, bitDecode_bitEncode, arc_one_infeasible]

/-- The product counts the lengths of both end tasks and of every task between them: the arc
`0 → 2` of weight `1` over lengths `1, 2, 3` in the order `0, 1, 2` stores `1 + 2 + 3 = 6`. -/
example : storageTime ([1, 2, 3], [(0, 2, 1)], 6) [0, 1, 2] = 6 := by decide

/-- Malformed: a task of length `0`. The feasibility predicate alone accepts it, so `WellFormed`
is what rejects it. -/
example : StorageTimeSequencingFeasible ([0], [], 1) ∧
    ¬ WellFormed (([0], [], 1) : StorageTimeSequencingInstance) ∧
    storageTimeSequencingDec (bitEncode (([0], [], 1) : StorageTimeSequencingInstance)) =
      false := by
  have hw : ¬ WellFormed (([0], [], 1) : StorageTimeSequencingInstance) := fun h => by
    simpa using h.1
  refine ⟨⟨[0], List.Perm.refl _, by simp, by decide⟩, hw, ?_⟩
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hw]

/-- Malformed: an arc to a missing task, a repeated arc, and `K = 0`. -/
example : ¬ WellFormed (([1], [(0, 1, 1)], 1) : StorageTimeSequencingInstance) ∧
    ¬ WellFormed (([1, 1], [(0, 1, 1), (0, 1, 2)], 1) : StorageTimeSequencingInstance) ∧
    ¬ WellFormed (([1], [], 0) : StorageTimeSequencingInstance) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa using h.2.1
  · simpa using h.2.2.1
  · simpa using h.2.2.2.2

/-- Malformed: the arcs `0 → 1 → 0` form a cycle. -/
example : ¬ WellFormed (([1, 1], [(0, 1, 1), (1, 0, 1)], 1) : StorageTimeSequencingInstance) := by
  intro h
  apply h.2.2.2.1 ⟨0, by decide⟩
  exact Relation.TransGen.tail (b := ⟨1, by decide⟩)
    (Relation.TransGen.single ⟨(0, 1, 1), by simp, rfl, rfl⟩) ⟨(1, 0, 1), by simp, rfl, rfl⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : storageTimeSequencingDec [true] = false := by
  have h : bitDecode (α := StorageTimeSequencingInstance) [true] = none := rfl
  simp [storageTimeSequencingDec, h]

end MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing
