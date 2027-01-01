/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphSatDecPolyManyOneRedDegreeBoundedConnectedSubgraph
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to degree-bounded connected subgraph
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace DegreeBoundedConnectedSubgraphSatDecPolyManyOneRedDegreeBoundedConnectedSubgraph

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph

private def satisfiable : CNF := [[(0, true), (1, false)], [(0, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)], [(0, true), (1, true)]]

-- One polynomial-time map preserves a satisfiable formula, a contradiction, and a malformed code.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    degreeBoundedConnectedSubgraphDec (f (encodeCNF satisfiable)) = true ∧
    degreeBoundedConnectedSubgraphDec (f (encodeCNF contradictory)) = false ∧
    degreeBoundedConnectedSubgraphDec (f [true]) = false := by
  obtain ⟨f, hpoly, hf⟩ := satDec_polyManyOneRed_degreeBoundedConnectedSubgraph
  refine ⟨f, hpoly, ?_, ?_, ?_⟩ <;> rw [← hf]
  · apply (satDec_encodeCNF _).mpr
    refine ⟨fun _ => false, fun c hc => ?_⟩
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, false, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · cases h : satDec (encodeCNF contradictory)
    · rfl
    · exfalso
      obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
      have forced (b : Bool) (hm : [(0, b)] ∈ contradictory) : v 0 = b := by
        obtain ⟨i, b', hi, hval⟩ := hv _ hm
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ b' = b := by simpa using hi
        exact hval
      exact Bool.noConfusion ((forced true (by simp [contradictory])).symm.trans
        (forced false (by simp [contradictory])))
  · exact satDec_of_decodeCNF_eq_none (by decide)

end DegreeBoundedConnectedSubgraphSatDecPolyManyOneRedDegreeBoundedConnectedSubgraph
end CSLibExtTest.Complexity.NPComplete
