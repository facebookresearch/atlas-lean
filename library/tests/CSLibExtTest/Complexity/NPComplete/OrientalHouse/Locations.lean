/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Locations

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Tile

-- In the last gap the outer auxiliary switch wraps around the main switch.
example : (wheelAt .three (some (⟨2, by decide⟩, true))).origin = (149, 98) := by decide
