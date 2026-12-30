/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Walk

/-!
# The two terminals and the third interior point
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Wires

private def sample : Tape :=
  ((0,0), [(1,0), (2,0), (3,0)], (4,0), (0,1), (0,-1), (4,1), (4,-1))

example : (rows true sample).length = 4 := by decide +kernel

example : (rows false sample).length = 5 := by decide +kernel

example : (rows true sample)[2]? = some ⟨(3,0), (3,0), .bend (4,0)⟩ := by decide +kernel

example : ((rows true sample).map (place (5,6)))[2]? =
    some ⟨(8,6), (0,0), .bend (9,6)⟩ := by decide +kernel
