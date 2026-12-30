/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Stamp

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Tile

-- A three-arm tile has twelve main ports and twelve auxiliary ports.
example : ((wheels .three).map (fun w => 2 * w.width)).sum = 24 := by decide
