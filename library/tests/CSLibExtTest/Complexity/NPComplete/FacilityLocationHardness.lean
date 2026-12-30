/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FacilityLocationHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-! # Tests for the reduction to FACILITY LOCATION -/

namespace MetaMathlibExt.Complexity.NPComplete.FacilityLocation

open Cslib.Complexity.Karp (encodeKG vertexCoverDec kgDec_encodeKG_eq_true toGraph)
open Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

-- Reject missing headers, truncated and surplus adjacency data, and a cover larger
-- than the entire vertex set. In contrast, the empty graph admits the empty cover.
example : convert [true] = [] := rfl
example : convert (encodeKG 1 2 []) = [] := rfl
example : convert (encodeKG 0 1 [false]) = [] := rfl
example : convert (encodeKG 2 1 []) = [] := by
  rw [convert_valid _ _ _ (by decide)]
  rfl

example : convert (encodeKG 0 0 []) = bitEncode (([], [], 0) : FacilityLocationInstance) := by
  rw [convert_valid _ _ _ (by decide)]
  rfl

-- The two clients of a three-vertex path can share the middle facility. Opening
-- it costs exactly the budget, not one unit per client.
example : facilityLocationDec (convert (encodeKG 1 3 [false, true, true])) = true := by
  let path : FacilityLocationInstance := ([1, 1, 1], [[0, 0, 2], [2, 0, 0]], 1)
  have he : convert (encodeKG 1 3 [false, true, true]) = bitEncode path := by
    rw [convert_valid _ _ _ (by decide)]
    rfl
  rw [he]
  simp only [facilityLocationDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [1, 1], rfl, by decide, [1], by decide, ?_,
    by decide, by decide⟩
  intro j hj
  obtain rfl : j = 1 := by simpa using hj
  exact ⟨0, by decide, rfl⟩

-- With one edge and zero budget, even a free assignment requires one opening.
example : facilityLocationDec (convert (encodeKG 0 2 [true])) = false := by
  rw [← convert_correct, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
  rintro ⟨_, s, hs, hcov⟩
  rw [Finset.card_eq_zero.mp hs] at hcov
  have ha : (toGraph 2 [true]).Adj 0 1 := ⟨by decide, rfl⟩
  simpa using hcov ha

-- A single polynomial-time map accepts a satisfiable formula, rejects contradictory
-- unit clauses, and rejects every malformed SAT input.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    facilityLocationDec (f (encodeCNF [[(1, true)]])) = true ∧
    facilityLocationDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    ∀ x, decodeCNF x = none → facilityLocationDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_facilityLocation
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht := hv [(1, true)] (by simp)
    have hf' := hv [(1, false)] (by simp)
    simp_all

end MetaMathlibExt.Complexity.NPComplete.FacilityLocation
