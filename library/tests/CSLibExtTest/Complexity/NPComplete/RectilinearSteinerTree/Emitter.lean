/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Emitter
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Emitter

-- Both headers end in false, even when the mask itself starts with false.
example : parse [true, false, true, true, false, false, true, false, false] =
    ⟨2, 1, [false, true, false, false]⟩ :=
  parse_ok 1 2 [false, true, false, false]

example : IsPolyTime fun w ↦ bitEncode (parse (padDense w)).instanceOf :=
  polyBoard (parse_ready.comp isPolyTime_padDense)
