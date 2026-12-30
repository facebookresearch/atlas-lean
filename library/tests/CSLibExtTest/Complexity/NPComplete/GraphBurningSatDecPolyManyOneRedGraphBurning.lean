/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphBurningSatDecPolyManyOneRedGraphBurning
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to graph burning

A single reduction distinguishes a satisfiable formula, two conflicting unit clauses,
and a malformed bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphBurningSatDecPolyManyOneRedGraphBurning

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.GraphBurning

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    graphBurningDec (f (encodeCNF [[(0, true)], [(1, false)]])) = true ∧
    graphBurningDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    graphBurningDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_graphBurning
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun x => decide (x = 0), ?_⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨0, true, by simp⟩
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨1, false, by simp⟩
  · rintro ⟨σ, hσ⟩
    have ht : σ 0 = true := by simpa using hσ [(0, true)] (by simp)
    have hn : σ 0 = false := by simpa using hσ [(0, false)] (by simp)
    simp [ht] at hn

end CSLibExtTest.Complexity.NPComplete.GraphBurningSatDecPolyManyOneRedGraphBurning
