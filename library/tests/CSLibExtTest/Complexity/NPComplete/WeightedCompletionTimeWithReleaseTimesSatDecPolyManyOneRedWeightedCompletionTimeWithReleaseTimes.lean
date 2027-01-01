/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesSatDecPolyManyOneRedWeightedCompletionTimeWithReleaseTimes
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to weighted completion time with release times

The same reduction accepts the image of a formula that forces two variables to be true,
rejects the image after adding a conflicting clause, and rejects the image of a truncated
length prefix.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace
  WeightedCompletionTimeWithReleaseTimesSatDecPolyManyOneRedWeightedCompletionTimeWithReleaseTimes

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

private def satisfiable : CNF := [[(3, true)], [(3, false), (7, true)]]

private def contradictory : CNF := satisfiable ++ [[(7, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    weightedCompletionTimeWithReleaseTimesDec (f (encodeCNF satisfiable)) = true ∧
    weightedCompletionTimeWithReleaseTimesDec (f (encodeCNF contradictory)) = false ∧
    weightedCompletionTimeWithReleaseTimesDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_weightedCompletionTimeWithReleaseTimes
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro c hc
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨3, true, by simp⟩
    · exact ⟨7, true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have forced {i : ℕ} {p : Bool} (hc : [(i, p)] ∈ contradictory) : v i = p := by
      obtain ⟨j, b, hm, hj⟩ := hv _ hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
      exact hj
    have h3 : v 3 = true := forced (by simp [contradictory, satisfiable])
    have h7 : v 7 = false := forced (by simp [contradictory])
    obtain ⟨i, p, hm, hi⟩ := hv [(3, false), (7, true)] (by simp [contradictory, satisfiable])
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [h3] at hi
    · simp [h7] at hi
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end WeightedCompletionTimeWithReleaseTimesSatDecPolyManyOneRedWeightedCompletionTimeWithReleaseTimes
end CSLibExtTest.Complexity.NPComplete
