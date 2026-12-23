/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKHardness

/-!
# Tests for the reduction from SAT to MINIMUM K-CONNECTED SUBGRAPH for every fixed K ≥ 2
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKHardness

open MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK
open Cslib.CookLevin Cslib.Logic.LegacyPL

example (K : ℕ) (hK : 2 ≤ K) :
    Cslib.Complexity.PolyManyOneRed satDec (minimumKConnectedSubgraphFixedKDec K) :=
  satDec_polyManyOneRed_minimumKConnectedSubgraphFixedK K hK

private def satisfiable : CNF := [[(0, true), (1, true)], [(1, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

-- For every fixed `K ≥ 2`, one map separates satisfiable, contradictory and malformed inputs.
example (K : ℕ) (hK : 2 ≤ K) :
    ∃ reduce : List Bool → List Bool, Cslib.Complexity.IsPolyTime reduce ∧
      minimumKConnectedSubgraphFixedKDec K (reduce (encodeCNF satisfiable)) = true ∧
      minimumKConnectedSubgraphFixedKDec K (reduce (encodeCNF contradictory)) = false ∧
      minimumKConnectedSubgraphFixedKDec K (reduce []) = false := by
  classical
  obtain ⟨reduce, hp, hr⟩ := satDec_polyManyOneRed_minimumKConnectedSubgraphFixedK K hK
  refine ⟨reduce, hp, ?_, ?_, ?_⟩ <;> rw [← hr, satDec]
  · have hs : encodeCNF satisfiable ∈ SATLang := by
      refine ⟨satisfiable, rfl, fun i => decide (i = 0), fun C hC => ?_⟩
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

end CSLibExtTest.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKHardness
