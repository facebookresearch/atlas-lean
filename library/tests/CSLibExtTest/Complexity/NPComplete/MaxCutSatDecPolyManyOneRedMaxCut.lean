/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaxCutSatDecPolyManyOneRedMaxCut
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to MAXIMUM CUT

A single polynomial-time map handles satisfiable, contradictory and malformed SAT inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxCutSatDecPolyManyOneRedMaxCut

open Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MaxCut

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maxCutDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    maxCutDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    maxCutDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maxCut
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => i == 1, ?_⟩
    intro clause hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨1, true, by decide, rfl⟩
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨0, false, by decide, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hlit, hx⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hlit', hy⟩ := hv [(0, false)] (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hlit)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hlit')
    exact Bool.noConfusion (hx.symm.trans hy)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.MaxCutSatDecPolyManyOneRedMaxCut
