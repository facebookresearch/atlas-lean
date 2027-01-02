/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EuclideanLineCoverSatDecPolyManyOneRedEuclideanLineCover
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace CSLibExtTest.Complexity.NPComplete.EuclideanLineCover

open MetaMathlibExt.Complexity.NPComplete.EuclideanLineCover
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec euclideanLineCoverDec :=
  satDec_polyManyOneRed_euclideanLineCover

example : NPHard euclideanLineCoverDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_euclideanLineCover

end CSLibExtTest.Complexity.NPComplete.EuclideanLineCover
