/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeNameCollisionTraceSwitch
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Sample the original name and the actual permutation. At a trace
-- with denominator four, use twelve equally likely permutation tickets
-- for each candidate: one mixes a three-cycle with a transposition,
-- the other with the identity. Count ordered-pair collisions directly.
example :
    let cell := fun (id : Bool) (k : ℕ) (i j : Fin 3) => ∑ t : Fin 12,
      let target := if t.val < (if id then k else 3*k) then
        (if id then i.val else (![1,0,2] : Fin 3 → ℕ) i) else (i.val+1)%3
      if target=j.val then 1 else (0:ℕ)
    let trace := fun id k => ∑ i : Fin 3,cell id k i i
    let coll := fun id k => ∑ i : Fin 3,∑ j : Fin 3,(cell id k i j)^2
    trace true 2=trace false 2 ∧ trace true 3=trace false 3 ∧
      coll false 2<coll true 2 ∧ coll true 3<coll false 3 := by decide
