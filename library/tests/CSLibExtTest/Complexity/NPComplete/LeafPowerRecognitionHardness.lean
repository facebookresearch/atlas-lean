/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.LeafPowerRecognitionHardness
import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.Transducer

open MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition Reduction
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec leafPowerRecognitionDec :=
  satDec_polyManyOneRed_leafPowerRecognition

-- A truncated pair cannot complete a clause.
example : reduceDense [true] = bitEncode ((1, []) : LeafPowerRecognitionInstance) := by decide

-- The sentinel is false even if the first bit of the following row is set.
example : mark 1 [false, false, true, false] 0 2 = 1 := by decide

-- One quartet tests all independent choices of three replicas at four positions.
example : (tests [(0, 1, 2, 3)]).length = 81 := by decide

-- The four occurrences of a single test have two matched edges and a short-short edge.
example : replicaGraph 4 [(0, 1, 2, 3)] =
    (8, [(0, 4), (4, 5), (4, 6), (1, 5), (2, 6), (6, 7), (3, 7)]) := by decide
