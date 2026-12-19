/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.Sublists
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass219

/-!
# Tests for weak-ascent Wilf equivalence in Class 219

The tests apply the counting theorem at length five, distinguish the two avoidance families,
and check a weak-ascent bound that fails despite pattern avoidance.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80, Theorem 11.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass219

open MetaMathlibExt

private abbrev leftPatterns : Finset (List ℕ) :=
  {[1, 0, 0], [1, 0, 1], [1, 0, 2], [2, 0, 1]}

private abbrev rightPatterns : Finset (List ℕ) :=
  {[1, 0, 0], [1, 1, 0], [1, 2, 0], [2, 0, 1]}

example : (weakAscentAvoiders rightPatterns 5).ncard =
    (weakAscentAvoiders leftPatterns 5).ncard :=
  (weakAscent_wilf_class219 5).symm

example : [0, 1, 1, 0] ∈ weakAscentAvoiders leftPatterns 4 := by
  refine ⟨rfl, by unfold IsWeakAscentSeq; decide, ?_⟩
  have hf : ∀ p ∈ leftPatterns, ∀ s ∈ [0, 1, 1, 0].sublistsLen p.length,
      ¬ ∀ i < p.length, ∀ j < p.length,
        (s.getD i 0 < s.getD j 0 ↔ p.getD i 0 < p.getD j 0) := by decide
  intro p hp ⟨s, hs, hl, ho⟩
  exact hf p hp s (List.mem_sublistsLen.mpr ⟨hs, hl⟩) ho

example : [0, 1, 1, 0] ∉ weakAscentAvoiders rightPatterns 4 := by
  intro hw
  apply hw.2.2 [1, 1, 0] (by simp)
  exact ⟨[1, 1, 0], by decide, rfl, by decide⟩

example : [0, 1, 0, 1] ∈ weakAscentAvoiders rightPatterns 4 := by
  refine ⟨rfl, by unfold IsWeakAscentSeq; decide, ?_⟩
  have hf : ∀ p ∈ rightPatterns, ∀ s ∈ [0, 1, 0, 1].sublistsLen p.length,
      ¬ ∀ i < p.length, ∀ j < p.length,
        (s.getD i 0 < s.getD j 0 ↔ p.getD i 0 < p.getD j 0) := by decide
  intro p hp ⟨s, hs, hl, ho⟩
  exact hf p hp s (List.mem_sublistsLen.mpr ⟨hs, hl⟩) ho

example : [0, 1, 0, 1] ∉ weakAscentAvoiders leftPatterns 4 := by
  intro hw
  apply hw.2.2 [1, 0, 1] (by simp)
  exact ⟨[1, 0, 1], by decide, rfl, by decide⟩

example : [0, 0, 2, 1, 0] ∈ weakAscentAvoiders rightPatterns 5 := by
  refine ⟨rfl, by unfold IsWeakAscentSeq; decide, ?_⟩
  have hf : ∀ p ∈ rightPatterns, ∀ s ∈ [0, 0, 2, 1, 0].sublistsLen p.length,
      ¬ ∀ i < p.length, ∀ j < p.length,
        (s.getD i 0 < s.getD j 0 ↔ p.getD i 0 < p.getD j 0) := by decide
  intro p hp ⟨s, hs, hl, ho⟩
  exact hf p hp s (List.mem_sublistsLen.mpr ⟨hs, hl⟩) ho

example : (∀ p ∈ leftPatterns, ¬ ContainsPattern [0, 2, 2, 0] p) ∧
    [0, 2, 2, 0] ∉ weakAscentAvoiders leftPatterns 4 := by
  constructor
  · have hf : ∀ p ∈ leftPatterns, ∀ s ∈ [0, 2, 2, 0].sublistsLen p.length,
        ¬ ∀ i < p.length, ∀ j < p.length,
          (s.getD i 0 < s.getD j 0 ↔ p.getD i 0 < p.getD j 0) := by decide
    intro p hp ⟨s, hs, hl, ho⟩
    exact hf p hp s (List.mem_sublistsLen.mpr ⟨hs, hl⟩) ho
  · intro hw
    have h := hw.2.1.2 1 (by decide)
    simp [wordWeakAscents] at h


example : [0, 1, 0, 2] ∈ weakAscentAvoiders rightPatterns 4 := by
  refine ⟨rfl, by unfold IsWeakAscentSeq; decide, ?_⟩
  have hf : ∀ p ∈ rightPatterns, ∀ s ∈ [0, 1, 0, 2].sublistsLen p.length,
      ¬ ∀ i < p.length, ∀ j < p.length,
        (s.getD i 0 < s.getD j 0 ↔ p.getD i 0 < p.getD j 0) := by decide
  intro p hp ⟨s, hs, hl, ho⟩
  exact hf p hp s (List.mem_sublistsLen.mpr ⟨hs, hl⟩) ho

example : [0, 1, 0, 2] ∉ weakAscentAvoiders leftPatterns 4 := by
  intro hw
  apply hw.2.2 [1, 0, 2] (by simp)
  exact ⟨[1, 0, 2], by decide, rfl, by decide⟩

example : [0, 1, 2, 0] ∈ weakAscentAvoiders leftPatterns 4 := by
  refine ⟨rfl, by unfold IsWeakAscentSeq; decide, ?_⟩
  have hf : ∀ p ∈ leftPatterns, ∀ s ∈ [0, 1, 2, 0].sublistsLen p.length,
      ¬ ∀ i < p.length, ∀ j < p.length,
        (s.getD i 0 < s.getD j 0 ↔ p.getD i 0 < p.getD j 0) := by decide
  intro p hp ⟨s, hs, hl, ho⟩
  exact hf p hp s (List.mem_sublistsLen.mpr ⟨hs, hl⟩) ho

example : [0, 1, 2, 0] ∉ weakAscentAvoiders rightPatterns 4 := by
  intro hw
  apply hw.2.2 [1, 2, 0] (by simp)
  exact ⟨[1, 2, 0], by decide, rfl, by decide⟩

example : IsWeakAscentSeq [0, 1, 0, 0] ∧
    [0, 1, 0, 0] ∉ weakAscentAvoiders leftPatterns 4 ∧
    [0, 1, 0, 0] ∉ weakAscentAvoiders rightPatterns 4 := by
  refine ⟨by unfold IsWeakAscentSeq; decide, ?_, ?_⟩
  all_goals
    intro hw
    apply hw.2.2 [1, 0, 0] (by simp)
    exact ⟨[1, 0, 0], by decide, rfl, by decide⟩

example : IsWeakAscentSeq [0, 0, 2, 0, 1] ∧
    [0, 0, 2, 0, 1] ∉ weakAscentAvoiders leftPatterns 5 ∧
    [0, 0, 2, 0, 1] ∉ weakAscentAvoiders rightPatterns 5 := by
  refine ⟨by unfold IsWeakAscentSeq; decide, ?_, ?_⟩
  all_goals
    intro hw
    apply hw.2.2 [2, 0, 1] (by simp)
    exact ⟨[2, 0, 1], by decide, rfl, by decide⟩

end MathlibExtTest.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass219
