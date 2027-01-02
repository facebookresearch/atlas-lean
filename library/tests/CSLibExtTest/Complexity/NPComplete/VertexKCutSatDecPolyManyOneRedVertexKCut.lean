/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.VertexKCutSatDecPolyManyOneRedVertexKCut
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Decision preservation for SAT to VERTEX K-CUT

The same reduction accepts a satisfiable formula and rejects both a contradictory formula
and an incomplete encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.VertexKCutSatDecPolyManyOneRedVertexKCut

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.VertexKCut
open MetaMathlibExt.ComplexityTheory

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    vertexKCutDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
    vertexKCutDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    vertexKCutDec (f [true, true, true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_vertexKCut
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    refine ⟨fun _ => true, fun c hc => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    obtain ⟨u, b, hm, hab⟩ := ha [(0, true)] (by simp)
    obtain ⟨v, c, hm', hac⟩ := ha [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm hm'
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hm'
    exact Bool.noConfusion (hab.symm.trans hac)
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.VertexKCutSatDecPolyManyOneRedVertexKCut
