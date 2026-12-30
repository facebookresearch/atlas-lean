/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Stream

/-!
# Row stride and attachment
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes Streets

example : baseX 1 1 = 57120012 := by decide +kernel

example (b : List Bool) :
    (entry 2 3 b ((wires 2 3 b).advance (openingAt 2 3 b))).pos = (0, 0) := by
  rw [start]
  rfl

example (u : Fin 2 × Fin 3) :
    shift table 2 3 u.1 u.2 =
      (baseX 2 3 + (u.2.val : ℤ) * 2480000, -((u.1.val : ℤ) * 2280000)) := rfl
