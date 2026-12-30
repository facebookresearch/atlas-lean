/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TopologicalBandwidthSatDecPolyManyOneRedTopologicalBandwidth
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to topological bandwidth

Check fresh vertex numbering across two paths and decision preservation by a single reduction.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace TopologicalBandwidthSatDecPolyManyOneRedTopologicalBandwidth

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth

example : subdivide (3, [(0, 1), (1, 2)], 2) [2, 1] =
    (6, [(0, 3), (3, 4), (4, 1), (1, 5), (5, 2)], 2) := by decide

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    topologicalBandwidthDec (f (encodeCNF [[(2, true), (7, true)], [(2, false)]])) = true ∧
    topologicalBandwidthDec (f (encodeCNF [[(2, true), (7, true)], [(2, false)],
      [(7, false)]])) = false ∧
    topologicalBandwidthDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_topologicalBandwidth
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 7), fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨7, true, by simp, rfl⟩
    · exact ⟨2, false, by simp, rfl⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have disj := hv [(2, true), (7, true)] (by simp)
    have left := hv [(2, false)] (by simp)
    have right := hv [(7, false)] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at left right disj
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₂⟩ := left
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₇⟩ := right
    obtain ⟨x, b, hm, he⟩ := disj
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [h₂] at he
    · simp [h₇] at he
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end TopologicalBandwidthSatDecPolyManyOneRedTopologicalBandwidth
end CSLibExtTest.Complexity.NPComplete
