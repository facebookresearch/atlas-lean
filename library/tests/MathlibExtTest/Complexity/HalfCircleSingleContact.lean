/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HalfCircleSingleContact
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the contact/miss bits and all starting slots, rather than
-- assigning a synthetic value to a split. One layout has an antipodal
-- pair plus adjacent unmatched appointments; the other has two pairs.
example :
    let count := fun (x : Fin 4 → ℕ) (hit miss : ℕ) => ∑ w : Fin 16,∑ s : Fin 8,
      let seen := ∑ j : Fin 4,if w.val.testBit j.val && decide ((x j+s.val)%8<4) then 1 else (0:ℕ)
      if seen=1 then ∏ j : Fin 4,(if w.val.testBit j.val then hit else miss) else 0
    let a := count ![0,4,1,2]; let b := count ![0,4,2,6]
    a 4 1>b 4 1 ∧ a 2 1=b 2 1 ∧ a 1 2<b 1 2 := by decide
