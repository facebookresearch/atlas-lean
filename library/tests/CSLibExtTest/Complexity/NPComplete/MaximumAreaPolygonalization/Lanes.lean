/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Lanes

/-!
# Switch leads, paired lanes and the pin cut
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes

example : (Source.five 4).sw 3 = (Source.five 0).sw 3 → False := by decide +kernel

example : (Sink.double 0).succ = Sink.double 3 := rfl
example : (Sink.double 1).succ = Sink.double 2 := rfl

example : ((Sink.pin.lead 5).reverse.map (Tiles.rot .south)) =
    [(-1000, -1500), (-1000, -2500), (10000, -2500)] := by decide +kernel

example : ∀ i, (Pass.elbow true).via i = (Pass.across true).via i → False := by
  decide +kernel
