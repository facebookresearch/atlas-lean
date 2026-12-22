/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ImpartialContextTests
import Mathlib.Tactic

/-! # Distinguishing heaps, redundant contexts, and an adaptive lower bound -/

open MetaMathlibExt MetaMathlibExt.SpragueGrundy MathlibExt.GameTheory.ContextTests Finset

namespace MathlibExtTest.GameTheory.ImpartialContextTests

-- A test on heaps 3 and 7 needs depth at least 3, even when arbitrary games are allowed.
example : ¬ (loses (nimHeap 3) (nimHeap 3) ↔ loses (nimHeap 7) (nimHeap 3)) ∧
    ¬ ∃ K, (∀ k, canPlay K k → k ≤ 2) ∧ ¬ (loses (nimHeap 3) K ↔ loses (nimHeap 7) K) := by
  have ne : ¬ SpragueGrundy.Equiv (nimHeap 3) (nimHeap 7) := fun h => by
    have eq := (equiv_nimHeap_iff_eq_of_equiv_nimHeap (G := nimHeap 3) (m := 3)
      (fun _ => Iff.rfl) 7).mp h
    omega
  obtain ⟨hit, _, low⟩ := least_separating_depth (nimHeap 3) (nimHeap 7) ne
  simp only [heap_value, show min 3 7 = 3 by decide] at hit low
  refine ⟨hit, fun ex => ?_⟩
  have contra : 3 ≤ 2 := low ex
  omega

-- Two tests suffice for three candidates even if none equals zero. Duplicating the same
-- test or adding an outside candidate cannot distinguish the two remaining inputs.
example : identifies {2, 5, 9} [nimHeap 5, nimHeap 2] ∧
    ¬ identifies {2, 5, 9} [nimHeap 2, nimHeap 2, nimHeap 4] := by
  simp only [identifies_iff, List.map_cons, List.map_nil, heap_value]; decide

-- When the possible nimber is already known there is no need to test a game.
example : identifies (range 1) [] := (optimal_test_count 0).1

-- Four equipossible candidate labels still cannot be identified by two adaptively
-- chosen P/N observations, even though there are four possible binary transcripts.
example (policy : List Bool → ImpartialGame) :
    ¬ (∀ G H : ImpartialGame, nimber G G.start ∈ range 4 → nimber H H.start ∈ range 4 →
      transcript policy G 2 = transcript policy H 2 → SpragueGrundy.Equiv G H) := by
  intro good; have h := adaptive_count_bound (range 4) 2 policy good
  norm_num at h

end MathlibExtTest.GameTheory.ImpartialContextTests
