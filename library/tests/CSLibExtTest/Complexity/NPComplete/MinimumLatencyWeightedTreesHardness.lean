/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTreesHardness
import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTreesMemNP
import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Generate
import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Schedule
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for minimum latency on weighted trees
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumLatencyWeightedTreesHardness

open Cslib.Complexity MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees

example : NPComplete minimumLatencyWeightedTreesDec :=
  NPComplete.mk minimumLatencyWeightedTrees_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_minimumLatencyWeightedTrees)

open Loads

example : run [] 0 = (3, [(0, 1, 72), (1, 2, 1)], 0, 179) := by decide

example : run [1] 1 = (0, [], 0, 0) := by decide

example : run [1, 1, 2] 3 = (0, [], 0, 0) := by decide

example : arm 1 2 5 = [(5, 0, 0), (5, 2, 7), (5, 4, 7)] := by decide

example : (List.range 5).map (slot 1) = [1, 1, 4, 7, 7] := by decide

example : gadget (bitEncode (([], 0) : List ℕ × ℕ)) 0 =
    bitEncode ((3, [(0, 1, 72), (1, 2, 1)], 0, 179) : MinimumLatencyWeightedTreesInstance) := by
  rw [gadget, bitDecode_bitEncode]
  rfl

end CSLibExtTest.Complexity.NPComplete.MinimumLatencyWeightedTreesHardness
