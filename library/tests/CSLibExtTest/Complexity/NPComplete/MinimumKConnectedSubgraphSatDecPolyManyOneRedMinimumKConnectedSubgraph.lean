/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphSatDecPolyManyOneRedMinimumKConnectedSubgraph

/-!
# Tests for the reduction from SAT to MINIMUM K-CONNECTED SUBGRAPH
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph

open Cslib.CookLevin Cslib.Logic.LegacyPL

private def satisfiable : CNF := [[(0, true), (1, true)], [(1, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
    minimumKConnectedSubgraphDec (reduce (encodeCNF satisfiable)) = true ∧
    minimumKConnectedSubgraphDec (reduce (encodeCNF contradictory)) = false ∧
    minimumKConnectedSubgraphDec (reduce []) = false := by
  classical
  obtain ⟨reduce, hp, hr⟩ := satDec_polyManyOneRed_minimumKConnectedSubgraph
  refine ⟨reduce, hp, ?_, ?_, ?_⟩ <;> rw [← hr, satDec]
  · have hs : encodeCNF satisfiable ∈ SATLang := by
      refine ⟨satisfiable, rfl, fun i => decide (i = 0), ?_⟩
      intro C hC
      simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact ⟨0, true, by simp, rfl⟩
      · exact ⟨1, false, by simp, rfl⟩
    simp [hs]
  · have hs : encodeCNF contradictory ∉ SATLang := by
      rintro ⟨φ, he, v, hv⟩
      obtain rfl := encodeCNF_injective he
      have ht := hv [(0, true)] (by simp [contradictory])
      have hf := hv [(0, false)] (by simp [contradictory])
      simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
      obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
      obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
      simp_all
    simp [hs]
  · have hs : [] ∉ SATLang := by
      rintro ⟨φ, he, _⟩
      have hd : decodeCNF [] = none := rfl
      rw [← he, decodeCNF_encodeCNF] at hd
      cases hd
    simp [hs]

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraph
