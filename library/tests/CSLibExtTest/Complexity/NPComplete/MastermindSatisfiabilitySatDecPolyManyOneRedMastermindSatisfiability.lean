/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import
 CSLibExt.Complexity.NPComplete.MastermindSatisfiabilitySatDecPolyManyOneRedMastermindSatisfiability
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to Mastermind satisfiability

Test the same reduction on a satisfiable formula, an inconsistent formula, and a bit string
that is not a formula encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MastermindSatisfiabilitySatDecPolyManyOneRedMastermindSatisfiability

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    mastermindSatisfiabilityDec (f (encodeCNF [[(0, true)], [(0, false), (1, true)]])) = true ∧
    mastermindSatisfiabilityDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    mastermindSatisfiabilityDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_mastermindSatisfiability
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, ?_⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  · intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rintro ⟨v, hv⟩
    obtain ⟨x, b, hm, hb⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hm', hc⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm hm'
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hm'
    exact Bool.noConfusion (hb.symm.trans hc)

end MastermindSatisfiabilitySatDecPolyManyOneRedMastermindSatisfiability
end CSLibExtTest.Complexity.NPComplete
