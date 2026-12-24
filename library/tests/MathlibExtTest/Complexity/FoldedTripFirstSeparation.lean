/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FoldedTripFirstSeparation
import Mathlib.Tactic

-- Enumerate ordered pairs of physical tickets; duplicates in these lists
-- are different tickets at the same site. Measure the actual unsigned gap.
private def trips (w : List ℕ) (d : ℕ) :=
  ((w.flatMap fun a => w.map fun b => (a-b)+(b-a)).count d)

example :
    let p := [0,1,1,2,2,3,4,5]
    let q := [0,1,2,2,3,4,4,5]
    trips p 5=trips q 5 ∧ trips p 4=trips q 4 ∧ trips p 3=trips q 3 ∧
      trips p 2+2=trips q 2 := by decide
