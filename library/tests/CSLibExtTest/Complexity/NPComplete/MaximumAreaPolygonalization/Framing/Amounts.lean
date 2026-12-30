/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Amounts

/-!
# Unaffordable links and the doubled area of a right triangle with unit legs
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

open Boundary

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

example : turn (Tiles.pt (0, 0)) (Tiles.pt (1, 0)) (Tiles.pt (0, 1)) = 1 := by
  rw [turn_pt, show tri (0, 0) (1, 0) (0, 1) = 1 by decide, Int.cast_one]

example (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) {a c : Pin d s}
    (hs : a.site ≠ c.site) (hh : ¬adj a.site c.site) :
    (budget d : ℝ) < toll (a.vertex true, a.vertex false) (c.vertex false, c.vertex true) :=
  lt_of_not_ge fun ht => hh (change h he hs true false ht).1

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
