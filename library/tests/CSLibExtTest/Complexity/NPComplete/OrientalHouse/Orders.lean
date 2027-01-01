/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Orders

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

-- At the dummy fork, arrival from below turns west before going east.
example : turn (signal .north) (42, 131) (42, 50) = (32, 50) := by decide +kernel

-- The center of a unary constraint must double back to its sole contact.
example : (tour (gate .north) ((gatePairs .north).map Prod.fst) (0, -260)).getLast?.map
    Prod.snd = some (0, -260) := by decide +kernel
