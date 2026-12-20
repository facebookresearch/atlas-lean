/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SecondDiscoveryFragmentation
import Mathlib.Tactic

-- Count ordered first and second names in a finite urn. After erasing all
-- tickets of the first name there are three possible residual urn sizes. A
-- common multiple puts their counts on the same integer scale.
private def tickets (k i : ℕ) := if i=0 then 8*k else if i=1 then 5*k else 5
private def ways (k target : ℕ) :=
  let scale := 10*k*(13*k)*(18*k-5)
  ((List.range (k+2)).map fun i => if i=target then 0 else
    tickets k i*tickets k target*(scale/(18*k-tickets k i))).sum

example : ways 2 1<ways 2 0 ∧ ways 4 0<ways 4 1 := by decide
