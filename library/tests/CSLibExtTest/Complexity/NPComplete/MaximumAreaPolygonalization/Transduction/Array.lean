/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Transduction.Array

/-!
# Single-cell boundary tests and traversal of variable-size masks
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction

example : mode 1 1 [true, false] 0 0 = ⟨true, false, true, true, true, true⟩ := rfl

example : mode 2 2 [false, false, false, false, false, true] 1 0 =
    ⟨false, true, true, false, false, true⟩ := rfl

example (t : Table) : Cslib.Complexity.PolynomialEncoding.PolyRaw
    (fun b : List Bool => blocks (draw t 1 b.length b)) :=
  blocksTime t (rows := fun _ : List Bool => [true]) (cols := id) (mask := id)
    (.const [true]) .id .id

example (d : Drawing) : (blocks d).length = d.rest.length := by simp [blocks]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction
