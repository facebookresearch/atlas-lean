/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairDelegateSeedingSwitch
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Assign twenty tickets to every voter and two tickets to each tie.
-- Count each pair's positive delegates through its three winning
-- cases, then count all eight three-delegate vote words separately.
example :
    let yes := fun (a b : ℕ) => 2*a*b+a*(20-b)+(20-a)*b
    let wins := fun (w : Fin 3 → ℕ) => ∑ n : Fin 8,
      if (∑ i : Fin 3,if n.val.testBit i.val then 1 else (0:ℕ))≥2 then
        ∏ i : Fin 3,(if n.val.testBit i.val then w i else 800-w i) else 0
    let first := fun a => wins ![yes a 7,yes 8 13,yes 10 11]
    let other := fun a => wins ![yes a 13,yes 7 11,yes 8 10]
    first 3<other 3 ∧ first 5=other 5 ∧ other 6<first 6 := by decide
