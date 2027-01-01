/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags

/-! # Boundary cases for TREEWIDTH OF COCOMPARABILITY GRAPHS -/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthCocomparability

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability

example : treewidthCocomparabilityDec ∈ Cslib.Complexity.NP := treewidthCocomparability_mem_NP

-- The tests apply to any successful decoding, and the sentinel need not be a treewidth row.
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (ascending)

example : Checks (fun n : ℕ => n ≠ 0) := (Checks.eq Reads.self (Reads.const 0)).not

example : Checks (fun z : List (ℕ × ℕ) × ℕ => ascending Prod.fst z.1 (z.2, 7) = true) :=
  Checks.ordered Reads.self.fst Reads.self.snd

-- For any number of isolated vertices, including zero, the complement is the comparability
-- graph of a chain and singleton bags suffice at width `0`.
example (n : ℕ) :
    treewidthCocomparabilityDec (bitEncode ((n, [], 0) : TreewidthInstance)) = true := by
  simp only [treewidthCocomparabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [WellFormed], (· < ·), inferInstance, fun u v => ?_⟩, ?_⟩
  · simp only [SimpleGraph.compl_adj, Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj, List.not_mem_nil, or_self, and_false, not_false_eq_true,
      and_true]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
  · exact treewidthAtMost_of_rankedBags (fun _ => 0) (fun _ => ∅) (fun _ => by simp)
      (fun u v h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h) (fun _ => Or.inl rfl)

-- One edge needs a bag with both endpoints, so width `0` fails.
example : treewidthCocomparabilityDec
    (bitEncode ((2, [(0, 1)], 0) : TreewidthInstance)) = false := by
  simp only [treewidthCocomparabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hf⟩
  obtain ⟨_, B, -, hw, he, -⟩ := TreewidthAtMost.rankedBags hf
  have hempty (v) : B v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hw v))
  have := he 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  simp [hempty] at this

-- An edge listed in both orientations is malformed.
example : treewidthCocomparabilityDec
    (bitEncode ((2, [(0, 1), (1, 0)], 1) : TreewidthInstance)) = false := by
  simp [treewidthCocomparabilityDec, CocomparabilityWellFormed, WellFormed]

example : treewidthCocomparabilityDec [] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.TreewidthCocomparability
