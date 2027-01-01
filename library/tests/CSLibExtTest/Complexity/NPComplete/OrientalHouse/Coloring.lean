/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Coloring

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

-- The free middle constraint meets its free input and both horizontal connections.
example : touches (cables 2 (some (.nand 0))) (24, 8) =
    [(5, false), (3, false), (4, false)] := by decide +kernel

example : outputs 3 (some (.nand 1)) = [(0, false), (3, true)] := by decide
