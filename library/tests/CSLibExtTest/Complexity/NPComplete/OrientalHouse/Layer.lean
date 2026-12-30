/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Layer

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Crossing

-- With either polarity, no interior lane can touch the west rim of the patch.
example (b : Bool) (r : Tile.Run) (hr : r ∈ panel (some b)) (e : r.box.lo.1 = 0) :
    r.a.2 = 544 ∧ r.b.2 = 544 := ((panel_clean _).2 _ hr).2.2.2.2.1 (.inl e)
