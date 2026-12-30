/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeBlockColorInventory
import Mathlib.Tactic

-- Enumerate color choices rather than using the inventory formula. Paint red
-- with two of three tickets. Assign three distinct colors in the second arm.
example :
    let rows : List (ℕ × ℕ × ℕ) := [(8,1,6),(3,5,7),(4,9,2)]
    let cols : List (ℕ × ℕ × ℕ) := [(8,3,4),(1,5,9),(6,7,2)]
    let bit : List ℕ := [0,1,1]
    let red := fun (xs : List (ℕ × ℕ × ℕ)) => xs.flatMap fun t => bit.flatMap fun a =>
      bit.flatMap fun b => bit.map fun c => a*t.1+b*t.2.1+c*t.2.2
    let color : List ℕ := [0,1,2]
    let both := fun (xs : List (ℕ × ℕ × ℕ)) => (xs.flatMap fun t => color.flatMap fun a =>
      color.flatMap fun b => color.map fun c =>
        let n := fun j => (if a=j then t.1 else 0)+(if b=j then t.2.1 else 0)+
          (if c=j then t.2.2 else 0)
        (n 0,n 1,n 2)).count (1,6,8)
    (List.range 16).map (fun k => (red rows).count k)=
      (List.range 16).map (fun k => (red cols).count k) ∧ both rows=1 ∧ both cols=0 := by decide
