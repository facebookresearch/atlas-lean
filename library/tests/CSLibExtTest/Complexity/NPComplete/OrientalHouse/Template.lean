/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Template

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Tile

-- Turning west, north and east into north, east and south leaves west vacant.
example :
    let T : Template := ⟨.three, 1⟩
    T.used 0 ∧ T.used 1 ∧ T.used 2 ∧ ¬T.used 3 := by decide +kernel
