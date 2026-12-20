/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Akari.Frames
import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostMemNP

/-! # Tests for EXPECTED RETRIEVAL COST and its frame operations -/

open MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCost
open MetaMathlibExt.BitstringEncoding

example : expectedRetrievalCostDec ∈ Cslib.Complexity.NP := expectedRetrievalCost_mem_NP

-- Read the sector and weight from a certificate row, with a default for a missing row.
open MetaMathlibExt.Complexity.NPComplete.Akari in
example : Reads (fun p : List (ℕ × ℕ) × ℕ => p.1.getD p.2 (0, 0)) :=
  Reads.input.fst.getD Reads.item (0, 0)

-- The probabilities need not have equal denominators or be in lowest terms.
example : expectedRetrievalCostDec
    (bitEncode (([(1, 3), (4, 6)], 2, 1) : ExpectedRetrievalCostInstance)) = true := by
  simp only [expectedRetrievalCostDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide +kernel, fun r => r, fun j => ⟨j, rfl⟩, by decide +kernel⟩

-- A zero-probability record can fill a sector. The cost is exactly the threshold.
example : expectedRetrievalCostDec
    (bitEncode (([(1, 1), (0, 1)], 2, 1) : ExpectedRetrievalCostInstance)) = true := by
  simp only [expectedRetrievalCostDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide +kernel, fun r => r, fun j => ⟨j, rfl⟩, by decide +kernel⟩

-- A zero denominator must be rejected even if the other probabilities already sum to one.
example : expectedRetrievalCostDec
    (bitEncode (([(1, 1), (0, 0)], 2, 1) : ExpectedRetrievalCostInstance)) = false := by
  simp [expectedRetrievalCostDec, bitDecode_bitEncode, WellFormed]

-- With three sectors, a single record of probability one incurs latency two on every visit.
example : ¬ExpectedRetrievalCostFeasible ([(1, 1), (0, 1), (0, 1)], 3, 1) := by
  unfold ExpectedRetrievalCostFeasible
  decide +kernel

#print axioms expectedRetrievalCost_mem_NP
