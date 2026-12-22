/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs

/-! # CLUSTER DELETION decoding and boundary cases -/

namespace CSLibExtTest.Complexity.NPComplete.ClusterDeletionDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ClusterDeletion

example (i : ClusterDeletionInstance) : clusterDeletionDec (bitEncode i) = true ↔
    WellFormed i ∧ ClusterDeletionFeasible i := by
  simp [clusterDeletionDec]

-- No vertices and no edges is a valid cluster graph.
example : clusterDeletionDec (bitEncode ((0, [], 0) : ClusterDeletionInstance)) = true := by
  simp only [clusterDeletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], Graph _, le_rfl, by simp, ?_⟩
  intro u
  exact Fin.elim0 u

-- The vertex count need not be bounded by the number of edges.
example (n : ℕ) : clusterDeletionDec (bitEncode ((n, [], 0) : ClusterDeletionInstance)) = true := by
  simp only [clusterDeletionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], ⊥, bot_le, ?_, ?_⟩
  · have h : Graph (n, [], 0) = ⊥ := by
      ext
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    rw [h]
    simp
  · exact fun _ _ ne hr => (ne (SimpleGraph.reachable_bot.mp hr)).elim

-- An edge given twice, even in opposite orientations, makes the instance malformed.
example : clusterDeletionDec
    (bitEncode ((2, [(0, 1), (1, 0)], 2) : ClusterDeletionInstance)) = false := by
  simp [clusterDeletionDec, WellFormed]

example : clusterDeletionDec
    (bitEncode ((2, [(0, 2)], 1) : ClusterDeletionInstance)) = false := by
  simp [clusterDeletionDec, WellFormed]

example : clusterDeletionDec [true] = false := by
  have h : bitDecode (α := ClusterDeletionInstance) [true] = none := rfl
  simp [clusterDeletionDec, h]

end CSLibExtTest.Complexity.NPComplete.ClusterDeletionDefs
