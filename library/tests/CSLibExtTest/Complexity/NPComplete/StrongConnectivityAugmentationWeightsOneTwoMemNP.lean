/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwoMemNP

/-! # Tests for the strong connectivity augmentation verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwo

open MetaMathlibExt.BitstringEncoding
open StrongConnectivityAugmentation (StrongConnectivityAugmentationInstance)

example : strongConnectivityAugmentationWeightsOneTwoDec ∈ Cslib.Complexity.NP :=
  strongConnectivityAugmentationWeightsOneTwo_mem_NP

-- An undecodable bit string is a no-instance.
example : strongConnectivityAugmentationWeightsOneTwoDec [] = false := by
  simp [strongConnectivityAugmentationWeightsOneTwoDec,
    show bitDecode (α := StrongConnectivityAugmentationInstance) [] = none by decide]

-- Empty and singleton digraphs require no arcs.
example : check ((0, [], [], 1), ([], [])) = true := by decide
example : check ((1, [], [[1]], 1), ([], [(0, 0)])) = true := by decide
example : check ((1, [], [[3]], 1), ([], [(0, 0)])) = false := by decide

private def triangle (B : ℕ) : StrongConnectivityAugmentationInstance :=
  (3, [], [[1, 1, 1], [1, 1, 2], [1, 1, 1]], B)

private def cycleCert : Certificate :=
  ([(0, 1), (1, 2), (2, 0)], [(0, 0), (1, 2), (2, 1)])

-- The directed cycle has different distances from and to zero and costs exactly four.
example : check (triangle 4, cycleCert) = true := by decide
example : check (triangle 3, cycleCert) = false := by decide

-- A repeated arc is paid for twice.
example : check (triangle 4, ((2, 0) :: cycleCert.1, cycleCert.2)) = false := by decide

-- Removing the return arc still leaves a path from zero to every vertex.
example : check (triangle 4, ([(0, 1), (1, 2)], cycleCert.2)) = false := by decide

-- An isolated intermediate vertex is rejected, with default ranks and with positive ranks.
example : check (triangle 4, ([(0, 2), (2, 0)], [(0, 0), (0, 0), (1, 1)])) = false := by decide
example : check (triangle 4, ([(0, 2), (2, 0)], [(0, 0), (2, 2), (1, 1)])) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwo
