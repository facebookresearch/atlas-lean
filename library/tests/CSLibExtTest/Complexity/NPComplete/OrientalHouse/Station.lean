/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Station

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example (P : Plan) : (Tile.centers (P.drawing.template P.firstPort).shape).length = 1 := by
  rw [P.cut_template]
  rfl
