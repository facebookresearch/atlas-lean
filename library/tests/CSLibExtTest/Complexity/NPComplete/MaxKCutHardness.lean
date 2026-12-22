/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxKCutHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# The full-cut threshold and NP-hardness of MAXIMUM k-CUT
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete MaxKCut
open Cslib.Complexity

-- With no edges the threshold is zero. Even zero parts suffice on the empty graph.
example : maxKCutDec (bitEncode ((0, [], 0, 0) : MaxKCutInstance)) = true := by
  refine (graphColoringDec_eq_maxKCutDec 0 [] 0).symm.trans ?_
  simp only [GraphColoring.graphColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [GraphColoring.WellFormed],
    ⟨SimpleGraph.Coloring.mk Fin.elim0 (fun {i} => Fin.elim0 i)⟩⟩

-- A loop is malformed, even though the simple graph used for coloring drops loops.
example : maxKCutDec (bitEncode ((1, [(0, 0)], 3, 1) : MaxKCutInstance)) = false := by
  refine (graphColoringDec_eq_maxKCutDec 1 [(0, 0)] 3).symm.trans ?_
  simp [GraphColoring.graphColoringDec, GraphColoring.WellFormed]

example : NPHard maxKCutDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_maxKCut
