/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTreeSatDecPolyManyOneRedMinimumCycleBasisSpanningTree

/-!
# Tests for the SAT reduction to MINIMUM CYCLE BASIS SPANNING TREE

The same polynomial-time map preserves acceptance of a satisfiable CNF and rejection
of a contradictory CNF and an undecodable word.
-/

namespace CSLibExtTest.Complexity.NPComplete

namespace MinimumCycleBasisSpanningTreeSatDecPolyManyOneRedMinimumCycleBasisSpanningTree

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumCycleBasisSpanningTree

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)], [(1, true)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    minimumCycleBasisSpanningTreeDec (f (encodeCNF satisfiable)) = true ∧
    minimumCycleBasisSpanningTreeDec (f (encodeCNF contradictory)) = false ∧
    minimumCycleBasisSpanningTreeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumCycleBasisSpanningTree
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), fun C hC => ?_⟩
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨a, b, hab, h₁⟩ := hv [(0, true)] (by simp [contradictory])
    obtain ⟨c, d, hcd, h₂⟩ := hv [(0, false)] (by simp [contradictory])
    simp only [List.mem_singleton, Prod.mk.injEq] at hab hcd
    obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨rfl, rfl⟩ := hcd
    exact Bool.noConfusion (h₁.symm.trans h₂)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MinimumCycleBasisSpanningTreeSatDecPolyManyOneRedMinimumCycleBasisSpanningTree

end CSLibExtTest.Complexity.NPComplete
