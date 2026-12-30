/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Geometry
import Mathlib.Tactic.Linarith

/-!
# Root and nonroot abscissas
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

example (h : Board d s adj r) (a : Pin d s) (ha : a.site = r) :
    (a.vertex false).1 = (a.vertex true).1 := by
  rw [(base_ends h ha).1, (base_ends h ha).2]
  rfl

example (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) (a : Pin d s)
    (ha : a.site ≠ r) : 0 < (a.vertex true).1 := by
  have hxy := inside h he a ha true
  linarith only [hxy.2.2.1, hxy.2.2.2, (anchors h he).pos]

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
