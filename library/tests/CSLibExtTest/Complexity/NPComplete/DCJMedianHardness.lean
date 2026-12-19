/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.DCJMedian.Hardness
import WantedExt.Complexity.NPComplete.DCJMedianWanted

namespace CSLibExtTest.Complexity.NPComplete.DCJMedianHardness

open MetaMathlibExt.Complexity.NPComplete.DCJMedian
open MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal
open MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Emit
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp

-- Main wanted theorem with exact type.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec dcjMedianDec :=
  satDec_polyManyOneRed_dcjMedian

-- Polynomial-time bitstring emitter witness and concrete checks on valid and malformed inputs.
example : MetaMathlibExt.ComplexityTheory.IsPolyTime convF := isPolyTime_convF
example : convF (encodeE 0 []) = bitEncode (colInstance 0 []) := convF_encodeE 0 []
example : convF (encodeE 2 [(0, 1)]) = bitEncode (colInstance 2 [(0, 1)]) :=
  convF_encodeE 2 [(0, 1)]
example : convF [] = [] := rfl
example : convF [true, true] = [] := rfl
example : convF [false, true] = [] := by
  simp [convF]; rw [parseEdges.eq_2]; rfl

end CSLibExtTest.Complexity.NPComplete.DCJMedianHardness
