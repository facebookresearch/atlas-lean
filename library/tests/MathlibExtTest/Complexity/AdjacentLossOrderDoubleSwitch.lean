/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdjacentLossOrderDoubleSwitch
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate all loss patterns and keep only words without adjacent
-- failures. The two orders have the same total trial mass at each load.
example :
    let mass := fun (w : Fin 7 → ℕ) (num den : ℕ) => ∑ hi : Fin 8,∑ lo : Fin 16,
      let m := hi.val*16+lo.val
      if (List.range 6).any (fun i => m.testBit i && m.testBit (i+1)) then 0 else
        ∏ j : Fin 7,(if m.testBit j.val then num*w j else den)
    let a := mass ![1,4,3,7,6,5,2]; let b := mass ![1,4,7,3,6,5,2]
    a 1 4<b 1 4 ∧ a 1 3=b 1 3 ∧ b 2 5<a 2 5 ∧ a 1 2=b 1 2 ∧ a 1 1<b 1 1 := by decide
