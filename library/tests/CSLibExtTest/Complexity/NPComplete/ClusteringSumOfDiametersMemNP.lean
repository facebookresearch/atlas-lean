/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ClusteringSumOfDiametersMemNP

/-!
# Tests for CLUSTERING with a bound on the sum of diameters

The two pairs in the four-point example have respective diameters two and three.
The proposed partition meets the budget five but not the budget four, even though each
individual diameter is less than four.
-/

namespace CSLibExtTest.Complexity.NPComplete.ClusteringSumOfDiametersMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance)
open MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters

private def pairs (b : ℕ) : ClusteringInstance :=
  ([[0, 2, 9, 9], [2, 0, 9, 9], [9, 9, 0, 3], [9, 9, 3, 0]], 2, b)

example : diameter (pairs 5) ∅ = 0 := by decide

example : diameter (pairs 5) {⟨2, by decide⟩, ⟨3, by decide⟩} = 3 := by decide

example : verify (bitEncode (pairs 5), witness (pairs 5) [0, 1, 2, 3] [0, 0, 1, 1] [2, 3]) =
    true := by
  apply verify_complete (bitDecode_bitEncode _)
  · unfold Valid
    decide
  · decide

-- Spending five cannot pass the sum check against a budget of four.
example : budget (bitEncode (4 : ℕ)) (bitEncode ([0, 2, 3] : List ℕ)) = false := by
  rw [← Bool.not_eq_true, budget_iff, value_encode]
  rintro ⟨ns, he, hs⟩
  have : [0, 2, 3] = ns := by simpa using congrArg (bitDecode (α := List ℕ)) he
  subst ns
  contradiction

-- Lowering one bound to meet the budget fails the within-cluster test.
example : ¬ Valid (pairs 4) [0, 1, 2, 3] [0, 0, 1, 1] [2, 2] := by
  unfold Valid
  decide

-- Repeating an index cannot hide a large entry.
example : ¬ Valid (pairs 4) [0, 1, 2, 2] [0, 0, 1, 1] [2, 2] := by
  unfold Valid
  decide

-- A spare label is forbidden even if the diameter bound would suffice.
example : clusteringSumOfDiametersDec (bitEncode (([[0]], 2, 5) : ClusteringInstance)) = false := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, c, hc, _⟩
  have h := Fintype.card_le_of_surjective c hc
  simp at h

example : clusteringSumOfDiametersDec (bitEncode (([[0, 1], [2, 0]], 2, 5) :
    ClusteringInstance)) = false := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨h, _⟩
  exact absurd (h.2.1 0 (by decide) 1 (by decide)) (by decide)

example : clusteringSumOfDiametersDec [true] = false := rfl

example : clusteringSumOfDiametersDec ∈ Cslib.Complexity.NP := clusteringSumOfDiameters_mem_NP

end CSLibExtTest.Complexity.NPComplete.ClusteringSumOfDiametersMemNP
