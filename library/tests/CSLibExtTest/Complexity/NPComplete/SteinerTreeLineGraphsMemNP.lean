/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.NPComplete.SteinerTreeLineGraphsMemNP

/-!
# Tests for STEINER TREE IN GRAPHS with unit weights on line graphs

The public decision problem rejects malformed inputs, but accepts an isolated vertex with no
terminals and positive budget. The private verifier is tested in the proving module.
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeLineGraphsMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeLineGraphs

example : steinerTreeLineGraphsDec ∈ Cslib.Complexity.NP := steinerTreeLineGraphs_mem_NP

-- The empty bit string does not encode an instance.
example : steinerTreeLineGraphsDec [] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [] = none := rfl
  simp [steinerTreeLineGraphsDec, h]

-- A graph without vertices is malformed, although the parent's condition holds vacuously.
example : steinerTreeLineGraphsDec (bitEncode ((0, [], [], 1) : SteinerTreeInstance)) = false := by
  classical
  simp [steinerTreeLineGraphsDec, WellFormed]

-- A zero budget fails even with no edges or terminals.
example (n : ℕ) : steinerTreeLineGraphsDec
    (bitEncode ((n, [], [], 0) : SteinerTreeInstance)) = false := by
  classical
  simp [steinerTreeLineGraphsDec, WellFormed]

-- Positive weights in the parent problem need not be unit weights.
example : steinerTreeLineGraphsDec (bitEncode ((2, [(0, 1, 2)], [0, 1], 2) :
    SteinerTreeInstance)) = false := by
  classical
  simp [steinerTreeLineGraphsDec, WellFormed]

-- A single isolated vertex with no terminals is feasible: it is the line graph of one edge.
example : steinerTreeLineGraphsDec (bitEncode ((1, [], [], 1) : SteinerTreeInstance)) = true := by
  classical
  simp only [steinerTreeLineGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp [SteinerTree.WellFormed], by simp, ?_, by decide, by decide⟩,
    [], by simp, by simp, by simp, by simp⟩
  exact IntervalGraphCompletionLineGraphs.isLineGraph_of_pairs (fun _ => (0, 1)) (by decide)
    (fun u v h => (h (Subsingleton.elim u v)).elim)
    (fun u v h => (h (Subsingleton.elim u v)).elim)

end CSLibExtTest.Complexity.NPComplete.SteinerTreeLineGraphsMemNP
