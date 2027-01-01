/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanSatDecPolyManyOneRedPrecedenceTimeLagMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Satisfiable, unsatisfiable and malformed inputs to the scheduling reduction -/

namespace CSLibExtTest.Complexity.NPComplete
namespace PrecedenceTimeLagMakespanSatDecPolyManyOneRedPrecedenceTimeLagMakespan

open MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    precedenceTimeLagMakespanDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    precedenceTimeLagMakespanDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    precedenceTimeLagMakespanDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_precedenceTimeLagMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), fun C hC => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    obtain ⟨x, b, hx, he⟩ := ha [(0, true)] (by simp)
    obtain ⟨y, c, hy, hf⟩ := ha [(0, false)] (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hx)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hy)
    rw [he] at hf
    contradiction
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end PrecedenceTimeLagMakespanSatDecPolyManyOneRedPrecedenceTimeLagMakespan
end CSLibExtTest.Complexity.NPComplete
