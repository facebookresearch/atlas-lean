/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Platform

/-!
# Distinct sites after extending the terminal
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes Streets

example (b : List Bool) : Function.Injective (pointAt 1 1 b) := point_inj _ _ _

example (b : List Bool) (i : (wires 2 3 b).Vertex) (h : i ≠ terminal 2 3 b) :
    0 < (pointAt 2 3 b i).1 := by
  rw [unchanged h]
  exact lt_of_le_of_lt (abs_nonneg _) (inside i).2

example : 10000 ≤ baseX 1 1 := baseX_lower _ _
