/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.BlockMap

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Tile

example : put (0, 0) 1 (-260, -260) = (520, 0) := by decide

-- The two frames give adjacent points at the outermost east-going track.
example : put (0, 0) 0 (terminal 90 20) + Block.delta 1 =
    put (1, 0) 0 (terminal (-90) (-20)) := by decide
