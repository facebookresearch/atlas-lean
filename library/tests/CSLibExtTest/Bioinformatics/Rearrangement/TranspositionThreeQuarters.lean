/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.TranspositionThreeQuarters
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Tests for the odd-cycle sorting bound

Reversing four interior entries is tight and no legal first cut increases the odd-cycle count.
-/

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

private def boundedCycle (n : ℕ) (p : List ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n + 1)).filter fun j => ∃ t : Fin (n + 1), (cycleSucc p)^[t.val] i = j

private def countBounded (n : ℕ) (p : List ℕ) : ℕ :=
  ((Finset.Icc 1 (n + 1)).filter fun i =>
    (∀ j ∈ boundedCycle n p i, i ≤ j) ∧ Odd (boundedCycle n p i).card).card

private def hasPeriods (n : ℕ) (p : List ℕ) : Bool :=
  decide (∀ i ∈ Finset.Icc 1 (n + 1), ∃ t : Fin (n + 1), (cycleSucc p)^[t.val + 1] i = i)

private theorem oddCycles_eq_countBounded {n : ℕ} {p : List ℕ} (h : hasPeriods n p = true) :
    oddCycles n p = countBounded n p := by
  classical
  have heq (i : ℕ) (hi : i ∈ Finset.Icc 1 (n + 1)) : cycleOf n p i = boundedCycle n p i := by
    obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), (cycleSucc p)^[t.val + 1] i = i := by
      exact of_decide_eq_true h i hi
    have hp : Function.IsPeriodicPt (cycleSucc p) (t.val + 1) i := ht
    ext j
    simp only [cycleOf, boundedCycle, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k % (t.val + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) t.isLt⟩,
        hp.iterate_mod_apply k⟩
    · rintro ⟨k, hk⟩
      exact ⟨k.val, hk⟩
  unfold oddCycles countBounded
  congr 1
  exact Finset.filter_congr fun i hi => by rw [heq i hi]

private def revFour : List ℕ := [0, 4, 3, 2, 1, 5]

private theorem revFour_count : oddCycles 4 revFour = 1 := by
  rw [oddCycles_eq_countBounded (by decide : hasPeriods 4 revFour = true)]
  decide

-- All ten legal first moves preserve the odd-cycle count.
private theorem revFour_first_move {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (hk : k ≤ 5) : oddCycles 4 (transposition revFour i j k) = oddCycles 4 revFour := by
  have check : ∀ i j k : Fin 6, 0 < i → i < j → j < k →
      hasPeriods 4 (transposition revFour i j k) = true ∧
      countBounded 4 (transposition revFour i j k) = 1 := by decide
  obtain ⟨hh, hc⟩ := check ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩ hi hij hjk
  exact (oddCycles_eq_countBounded hh).trans (hc.trans revFour_count.symm)

-- A neutral move followed by two gains of two sorts this tight example.
example : SortingByTranspositionsFeasible (revFour, 3) ∧ 4 * 3 + 3 * oddCycles 4 revFour = 15 := by
  refine ⟨⟨[(1, 2, 3), (1, 3, 4), (1, 4, 5)], by decide, ?_, rfl⟩, by rw [revFour_count]⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> decide


-- The proved API applies at the empty interior and to a nontrivial framed list.
example : ∃ m, SortingByTranspositionsFeasible ([0, 1], m) ∧ 4 * m + 3 * oddCycles 0 [0,
    1] ≤ 3 := by
  exact exists_sortsWithin_three_quarters 0 rfl (by unfold WellFormed; decide)

example : ∃ m, SortingByTranspositionsFeasible (revFour, m) ∧ 4 * m ≤ 12 := by
  obtain ⟨m, hs, hm⟩ := exists_sortsWithin_three_quarters (p :=
      revFour) 4 rfl (by unfold WellFormed; decide)
  rw [revFour_count] at hm
  exact ⟨m, hs, by omega⟩

-- These three backward triples are shattered but no pair alternates.  The middle mark of the
-- first triple is separated from its two neighbors by marks of different crossing cycles.
example :
    let ord := [0, 3, 1, 6, 2, 7, 4, 8, 5]
    CycleGraph.MarkedEdges.needed 9 ord = true ∧
      ∃ a b c, CycleGraph.MarkedEdges.checkState
        (CycleGraph.MarkedEdges.groupState 9 ord) a b c = true := by
  dsimp only
  have needed : CycleGraph.MarkedEdges.needed 9 [0, 3, 1, 6, 2, 7, 4, 8, 5] = true := by decide
  exact ⟨needed, CycleGraph.MarkedEdges.find_checked_plan (.inr ⟨rfl, by decide⟩) needed⟩

end WantedExt.Biology.ComputationalBiology.TranspositionWanted
