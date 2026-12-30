/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Drawing

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- A missing south port joins east directly to west. The other two
-- turns complete the three-cycle at the junction.
example :
    let r := around (fun d => decide (d ≠ 2))
    r 1 = 3 ∧ r 3 = 0 ∧ r 0 = 1 := by decide

example : around (fun d => decide (d = 3)) 3 = 3 := by decide
