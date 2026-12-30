/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Binary

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- Between two constraints the two endpoint neighbors are distinct signals.
example :
    let w : Wire := ⟨true, true, true⟩
    w.count = 8 ∧ w.gate 1 = false ∧ w.gate 7 = false ∧
    w.pos 12 6 = 6 ∧ w.pos 12 7 = 11 ∧ w.value false 7 = true := by decide

example :
    let w : Wire := ⟨false, false, false⟩
    w.count = 4 ∧ w.value true 3 = true := by decide
