/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EvenHoleThroughVertexSatDecPolyManyOneRedEvenHoleThroughVertex
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for SAT reducing to EVEN HOLE THROUGH A GIVEN VERTEX

The examples check EVEN HOLE THROUGH A GIVEN VERTEX on concrete instances: a `4`-cycle is
accepted, a triangle (too small for a hole) is rejected, and malformed and undecodable inputs
are rejected. The reduction then preserves accepted, rejected and undecodable SAT inputs, and
NP-hardness transfers from SAT.
-/

namespace CSLibExtTest.Complexity.NPComplete.EvenHoleThroughVertexSatDecPolyManyOneRed

open MetaMathlibExt.Complexity.NPComplete.EvenHoleThroughVertex
open MetaMathlibExt.Complexity.NPComplete.OddHoleThroughVertex (Graph WellFormed)
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin

/-! ### EVEN HOLE THROUGH A GIVEN VERTEX on concrete instances -/

private abbrev square : EvenHoleThroughVertexInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 0)

private abbrev triangle : EvenHoleThroughVertexInstance := (3, [(0, 1), (1, 2), (0, 2)], 0)

-- The `4`-cycle itself is an even hole through vertex `0`.
private theorem square_feasible : EvenHoleThroughVertexFeasible square := by
  let f : SimpleGraph.cycleGraph 4 ↪g Graph square :=
    { toFun := id
      inj' := Function.injective_id
      map_rel_iff' := by
        intro i j
        simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
        revert i j
        decide }
  exact ⟨4, le_rfl, ⟨2, rfl⟩, f, 0, rfl⟩

example : evenHoleThroughVertexDec (bitEncode square) = true := by
  classical
  have hw : WellFormed square := by
    unfold WellFormed
    decide
  simp [evenHoleThroughVertexDec, hw, square_feasible]

-- A hole has at least four vertices, so a graph on three vertices has none.
private theorem triangle_infeasible : ¬ EvenHoleThroughVertexFeasible triangle := by
  rintro ⟨k, hk, -, f, -⟩
  have h := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at h
  omega

example : evenHoleThroughVertexDec (bitEncode triangle) = false := by
  classical
  simp [evenHoleThroughVertexDec, triangle_infeasible]

-- The given vertex `4` is out of range: malformed.
example : evenHoleThroughVertexDec
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0)], 4) : EvenHoleThroughVertexInstance)) =
      false := by
  classical
  simp [evenHoleThroughVertexDec, WellFormed]

example : evenHoleThroughVertexDec [] = false := by
  classical
  rfl

/-! ### The reduction on SAT inputs -/

private theorem accepted_sat :
    satDec (encodeCNF [[(0, true)], [(1, false)]]) = true := by
  classical
  have hs : CNFSat [[(0, true)], [(1, false)]] := by
    refine ⟨fun x => decide (x = 0), ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  have hm : encodeCNF [[(0, true)], [(1, false)]] ∈ SATLang :=
    ⟨_, rfl, hs⟩
  simp [satDec, hm]

private theorem rejected_sat :
    satDec (encodeCNF [[(0, true)], [(0, false)]]) = false := by
  classical
  have hn : ¬ CNFSat [[(0, true)], [(0, false)]] := by
    rintro ⟨v, hv⟩
    have ht := hv [(0, true)] (by simp)
    have hf := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨x, b, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨y, b, ⟨rfl, rfl⟩, hf⟩ := hf
    exact Bool.noConfusion (ht.symm.trans hf)
  have hm : encodeCNF [[(0, true)], [(0, false)]] ∉ SATLang := by
    rintro ⟨φ, he, hs⟩
    have hφ := encodeCNF_injective he
    subst φ
    exact hn hs
  simp [satDec, hm]

private theorem undecodable_sat : satDec [] = false := by
  classical
  have hm : ([] : List Bool) ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    have hd := congrArg decodeCNF he
    simp only [decodeCNF_encodeCNF] at hd
    cases hd
  simp [satDec, hm]

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      evenHoleThroughVertexDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
      evenHoleThroughVertexDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      evenHoleThroughVertexDec (f []) = false := by
  obtain ⟨f, hp, hc⟩ := satDec_polyManyOneRed_evenHoleThroughVertex
  exact ⟨f, hp, (hc _).symm.trans accepted_sat,
    (hc _).symm.trans rejected_sat, (hc _).symm.trans undecodable_sat⟩

/-- EVEN HOLE THROUGH A GIVEN VERTEX is NP-hard. -/
example : Cslib.Complexity.NPHard evenHoleThroughVertexDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    (fun A hA => Cslib.Complexity.CookLevin.Hardness.satDec_npHard A hA)
    satDec_polyManyOneRed_evenHoleThroughVertex

end CSLibExtTest.Complexity.NPComplete.EvenHoleThroughVertexSatDecPolyManyOneRed
