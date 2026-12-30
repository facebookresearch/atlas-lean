/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Ports

/-!
# Slots of a three-way junction and separation within a site
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

example (b : ℕ) (x y z w : Z) :
    ((ports b ⟨x, y, .corner z w⟩).map Port.slot).Nodup :=
  slots _ _

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

example (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) (a c : Pin d s)
    (hs : a.site = c.site) (hp : a.port.slot ≠ c.port.slot) :
    det a.port.ray (c.port.offset - a.port.offset) ≠ 0 :=
  offset_ne h he (fun e => hp (congrArg (fun q => q.port.slot) e)) hs

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
