/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Encoding

/-!
# Distinct twins and the decoded point count
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

example (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) (a : Pin d s) :
    a.vertex false ≠ a.vertex true :=
  (vertex_inj h he).ne (show (a, false) ≠ (a, true) by simp)

example (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    (instanceOf d).1.length = (ordinary d).length + 4 := by
  simpa using (encoded_frame h he).vertices.length_eq

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
