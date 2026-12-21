/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphHomomorphismTriangle
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismTriangle

open MetaMathlibExt.BitstringEncoding
open GraphHomomorphismIdentification

example : graphHomomorphismTriangleDec ∈ Cslib.Complexity.NP :=
  graphHomomorphismTriangle_mem_NP

-- Identifying the ends of a three-edge path produces the triangle. The first edge is
-- listed backwards and the vertex count has a noncanonical encoding.
example : graphHomomorphismTriangleDec (delimit [false, false] ++
    bitEncode ([(1, 0), (1, 2), (2, 3)] : List (ℕ × ℕ))) = true := by
  let i : GraphHomomorphismTriangleInstance := (4, [(1, 0), (1, 2), (2, 3)])
  have hd : bitDecode (delimit [false, false] ++ bitEncode i.2) = some i := by decide
  have hw : WellFormed (withTriangle i) := by unfold WellFormed; decide
  have hf : GraphHomomorphismIdentificationFeasible (withTriangle i) := by
    let f : Fin 4 → Fin 3 := fun v => ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · unfold Function.Surjective
      decide
    · simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Set.mem_ofPred_eq, GraphG,
        Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      decide
    · ext a b
      simp only [SimpleGraph.map_adj', GraphG, GraphH, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj]
      fin_cases a <;> fin_cases b <;> decide
  change graphHomomorphismTriangleDec (delimit [false, false] ++ bitEncode i.2) = true
  simp [graphHomomorphismTriangleDec, hd, hw, hf]

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismTriangle
