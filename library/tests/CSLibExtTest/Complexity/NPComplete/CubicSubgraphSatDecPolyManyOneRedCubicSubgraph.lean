/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CubicSubgraphSatDecPolyManyOneRedCubicSubgraph
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT to CUBIC SUBGRAPH reduction tests

One reduction must handle a satisfiable two-variable formula, an unsatisfiable formula with
the same disjunction and two negative unit clauses, and a malformed encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.CubicSubgraphSatDecPolyManyOneRedCubicSubgraph

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CubicSubgraph

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    cubicSubgraphDec (f (encodeCNF [[(0, true), (1, true)], [(1, false)]])) = true ∧
    cubicSubgraphDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)], [(1, false)]])) = false ∧
    cubicSubgraphDec (f []) = false := by
  obtain ⟨f, hp, he⟩ := satDec_polyManyOneRed_cubicSubgraph
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun x => x == 0, by simp⟩
  · rw [← he, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    simp at hv
    obtain ⟨⟨x, hx⟩, h₀, h₁⟩ := hv
    rcases hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.CubicSubgraphSatDecPolyManyOneRedCubicSubgraph
