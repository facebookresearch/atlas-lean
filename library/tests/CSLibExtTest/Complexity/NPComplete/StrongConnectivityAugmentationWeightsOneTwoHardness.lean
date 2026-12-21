/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwoHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# The instance map and NP-hardness of STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2
-/

namespace CSLibExtTest.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwoHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete StrongConnectivityAugmentationWeightsOneTwo
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec strongConnectivityAugmentationWeightsOneTwoDec :=
  satDec_polyManyOneRed_strongConnectivityAugmentationWeightsOneTwo

example : NPHard strongConnectivityAugmentationWeightsOneTwoDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_strongConnectivityAugmentationWeightsOneTwo

-- One edge on two vertices: the apex `2`, weight `1` on the edge and on the pairs with the apex,
-- weight `2` on the diagonal, and the bound `3`.
example : toInstance (2, [(0, 1)]) = (3, [], [[2, 1, 1], [1, 2, 1], [1, 1, 2]], 3) := by decide

-- Unjoined vertices get weight `2`.
example : toInstance (3, [(0, 1), (1, 2)]) =
    (4, [], [[2, 1, 2, 1], [1, 2, 1, 1], [2, 1, 2, 1], [1, 1, 1, 2]], 4) := by decide

-- A repeated edge, a reversed edge, an endpoint out of range, a loop, no vertices, or more than
-- `|E| + 1` vertices give the malformed instance.
example : toInstance (2, [(0, 1), (0, 1)]) = (0, [], [], 0) := by decide
example : toInstance (2, [(0, 1), (1, 0)]) = (0, [], [], 0) := by decide
example : toInstance (2, [(0, 2)]) = (0, [], [], 0) := by decide
example : toInstance (2, [(1, 1)]) = (0, [], [], 0) := by decide
example : toInstance (0, []) = (0, [], [], 0) := by decide
example : toInstance (3, [(0, 1)]) = (0, [], [], 0) := by decide

example : strongConnectivityAugmentationWeightsOneTwoDec (bitEncode
    ((0, [], [], 0) : StrongConnectivityAugmentation.StrongConnectivityAugmentationInstance)) =
      false := by
  simp [strongConnectivityAugmentationWeightsOneTwoDec, WellFormed,
    StrongConnectivityAugmentation.WellFormed]

-- The decision is preserved on every bit string.
example (x : List Bool) : HamiltonianPathUndirected.hamiltonianPathUndirectedDec x =
    strongConnectivityAugmentationWeightsOneTwoDec (reduce x) :=
  reduce_correct x

end CSLibExtTest.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwoHardness
