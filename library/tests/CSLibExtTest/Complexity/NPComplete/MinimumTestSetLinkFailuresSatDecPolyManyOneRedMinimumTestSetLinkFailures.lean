/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumTestSetLinkFailuresSatDecPolyManyOneRedMinimumTestSetLinkFailures
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduction tests for minimum test set for locating single link failures

The same polynomial-time reduction accepts two compatible unit clauses and rejects two
contradictory unit clauses and a valid formula followed by an extra bit.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MinimumTestSetLinkFailuresSatDecPolyManyOneRedMinimumTestSetLinkFailures

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSetLinkFailures

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumTestSetLinkFailuresDec (f (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
    minimumTestSetLinkFailuresDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    minimumTestSetLinkFailuresDec (f (encodeCNF [[(1, true)]] ++ [false])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumTestSetLinkFailures
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => i == 1, ?_⟩
    intro clause hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨2, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MinimumTestSetLinkFailuresSatDecPolyManyOneRedMinimumTestSetLinkFailures
end CSLibExtTest.Complexity.NPComplete
