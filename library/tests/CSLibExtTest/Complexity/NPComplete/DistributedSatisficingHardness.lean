/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DistributedSatisficingHardness
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-! # Tests for the reduction from SAT to DISTRIBUTED SATISFICING -/

namespace CSLibExtTest.Complexity.NPComplete.DistributedSatisficingHardness

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec distributedSatisficingDec :=
  satDec_polyManyOneRed_distributedSatisficing

-- Even when the edge list is empty, both agents must give the same answer at a vertex.
example : table 1 (bitEncode ([] : List (ℕ × ℕ))) =
    [(0, 0, 0, 0), (0, 0, 1, 1), (0, 0, 2, 2)] := by decide

-- A single oriented entry excludes equal answers only in the listed order.
example : let rows := table 2 (bitEncode ([(0, 1)] : List (ℕ × ℕ)))
    (0, 1, 2, 2) ∉ rows ∧ (0, 1, 2, 0) ∈ rows ∧ (1, 0, 2, 2) ∈ rows := by
  simp [mem_table]

-- A repeated edge is legal in the output of the SAT-to-3-COLOR reduction.
example : distributedSatisficingDec (convertGraph (encodeE 2 [(0, 1), (0, 1)])) = true := by
  rw [← convertGraph_correct (by decide), col3Dec_encodeE_eq_true,
    colorable_iff_exists_colProper (by decide)]
  exact ⟨by decide, fun i => Fin.ofNat 3 i, by unfold ColProper; decide⟩

-- Undecodable SAT input goes to the four-clique, hence to a no-instance.
example (x : List Bool) (h : Cslib.CookLevin.decodeCNF x = none) :
    distributedSatisficingDec (convertGraph (reduceCol x)) = false := by
  rw [reduceCol, h]
  change distributedSatisficingDec (convertGraph noCol) = false
  rw [← col3Dec_noCol, noCol]
  exact (convertGraph_correct (by decide)).symm

#print axioms satDec_polyManyOneRed_distributedSatisficing

end CSLibExtTest.Complexity.NPComplete.DistributedSatisficingHardness
