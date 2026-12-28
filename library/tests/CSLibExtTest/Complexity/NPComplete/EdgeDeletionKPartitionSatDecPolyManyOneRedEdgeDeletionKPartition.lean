/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.EdgeDeletionKPartitionSatDecPolyManyOneRedEdgeDeletionKPartition

import CSLibExt.Computability.Complexity.Basic
import Mathlib.Tactic

/-!
# Tests for fixed-part edge deletion

The reduction applies to two parts and to every larger fixed number. A weighted triangle
checks the distinction between two and three colors, and invalid instances are rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.EdgeDeletionKPartition

open MetaMathlibExt.Complexity.NPComplete.EdgeDeletionKPartition
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (edgeDeletionKPartitionDec 2) :=
  satDec_polyManyOneRed_edgeDeletionKPartition 2 (by decide)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (edgeDeletionKPartitionDec 4) :=
  satDec_polyManyOneRed_edgeDeletionKPartition 4 (by decide)

example (k : ℕ) (hk : 2 ≤ k) (L : Cslib.Complexity.DecisionProblem)
    (h : Cslib.Complexity.PolyManyOneRed L Cslib.CookLevin.satDec) :
    Cslib.Complexity.PolyManyOneRed L (edgeDeletionKPartitionDec k) :=
  h.trans (satDec_polyManyOneRed_edgeDeletionKPartition k hk)

private def triangle : EdgeDeletionKPartitionInstance :=
  (3, [(0, 1, 4), (0, 2, 4), (1, 2, 4)], 3)

example : WellFormed triangle := by simp [WellFormed, edges, triangle]

example : monochromaticWeight triangle [0, 1, 2] = 0 := by decide

example : monochromaticWeight triangle [0, 1, 0] = 4 := by decide

example : EdgeDeletionKPartitionFeasible 3 triangle := by
  refine ⟨[0, 1, 2], rfl, ?_, by decide⟩
  intro v hv
  change v < 3 at hv
  interval_cases v <;> decide

example : ¬EdgeDeletionKPartitionFeasible 2 triangle := by
  rintro ⟨c, _, hr, hb⟩
  have h0 := hr 0 (by decide)
  have h1 := hr 1 (by decide)
  have h2 := hr 2 (by decide)
  have same : c.getD 0 0 = c.getD 1 0 ∨ c.getD 0 0 = c.getD 2 0 ∨
      c.getD 1 0 = c.getD 2 0 := by omega
  change monochromaticWeight triangle c ≤ 3 at hb
  simp only [monochromaticWeight, triangle, List.filter_cons, List.filter_nil] at hb
  split_ifs at hb <;> simp_all

example (k : ℕ) : edgeDeletionKPartitionDec k [] = false := rfl

example (k : ℕ) : edgeDeletionKPartitionDec k (bitEncode ((2, [(0, 1, 0)], 1) :
    EdgeDeletionKPartitionInstance)) = false := by
  simp [edgeDeletionKPartitionDec, WellFormed]

example (k : ℕ) : edgeDeletionKPartitionDec k (bitEncode ((0, [], 0) :
    EdgeDeletionKPartitionInstance)) = false := by
  simp [edgeDeletionKPartitionDec, WellFormed]

end CSLibExtTest.Complexity.NPComplete.EdgeDeletionKPartition
