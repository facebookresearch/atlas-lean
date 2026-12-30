/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Stitches

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Tile

-- Of all the switches in the first tile only the main one receives the cut.
example (m : Shape) : ((wheels m).filter (fun w => w.cut true)).length = 1 := by
  cases m <;> decide
