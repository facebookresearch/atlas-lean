/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomCapVarianceCrossing
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Use the same three Bernoulli tickets and cap lottery to compute both
-- actual integer counts. Variance times squared total catalogue size
-- is W times the second raw sum minus the squared first sum.
example :
    let weight := fun (w : Fin 8) => ∏ i : Fin 3,(if w.val.testBit i.val then 5 else 7)
    let moment := fun (post : Bool) (a k : ℕ) => ∑ w : Fin 8,∑ t : Fin 4,
      let total := ∑ i : Fin 3,if w.val.testBit i.val then 1 else 0
      let v := if t.val<a then (if post then min 2 total else total-(if w.val.testBit 2 then 1 else 0)) else total
      weight w*v^k
    let var := fun flag a => (moment flag a 0)*(moment flag a 2)-(moment flag a 1)^2
    var true 1<var false 1 ∧ var false 3<var true 3 := by decide
