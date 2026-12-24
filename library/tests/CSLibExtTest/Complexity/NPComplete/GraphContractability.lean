/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphContractability
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # SAT-to-GRAPH CONTRACTABILITY reduction tests -/

namespace MetaMathlibExt.Complexity.NPComplete.GraphContractability

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open ComplexityTheory

private def satisfiable : CNF := [[(0, true)], [(1, false)]]
private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ reduce : List Bool → List Bool,
    IsPolyTime reduce ∧
      graphContractabilityDec (reduce (encodeCNF satisfiable)) = true ∧
      graphContractabilityDec (reduce (encodeCNF contradictory)) = false ∧
      graphContractabilityDec (reduce [true]) = false := by
  have hs : satDec (encodeCNF satisfiable) = true := by
    apply (satDec_encodeCNF _).mpr
    refine ⟨fun i => i == 0, ?_⟩
    intro c hc
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, false, by simp, rfl⟩
  have hn : satDec (encodeCNF contradictory) = false := by
    rw [← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    obtain ⟨x, b, hxb, hb⟩ := ha [(0, true)] (by simp [contradictory])
    obtain ⟨y, c, hyc, hc⟩ := ha [(0, false)] (by simp [contradictory])
    simp only [List.mem_singleton, Prod.mk.injEq] at hxb hyc
    obtain ⟨rfl, rfl⟩ := hxb
    obtain ⟨rfl, rfl⟩ := hyc
    rw [hb] at hc
    contradiction
  obtain ⟨reduce, hp, h⟩ := satDec_polyManyOneRed_graphContractability
  exact ⟨reduce, hp, (h _).symm.trans hs, (h _).symm.trans hn,
    (h _).symm.trans (satDec_of_decodeCNF_eq_none rfl)⟩

end MetaMathlibExt.Complexity.NPComplete.GraphContractability
