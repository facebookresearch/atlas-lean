/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Gaps

/-!
# Coordinates and threshold of an encoded drawing
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout

example (d : Drawing) : (instanceOf d).2.2 = 2 := rfl

example (d : Drawing) :
    (instanceOf d).1.length = 4 + (d.rest.flatMap (points d.bound)).length := by
  simp only [instanceOf, vertices, List.length_map, List.length_append]
  rfl

example (z : ℤ) : ((parts z).1 : ℤ) - (parts z).2 = z := by
  unfold parts
  omega
