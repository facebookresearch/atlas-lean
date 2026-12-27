/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoConfirmationPatrolFrequency
import Mathlib.Tactic

-- Forward propagate integer weights of paths with waiting or one success. Charge
-- each gap only while still waiting for a second confirmation. Weight the
-- initial phase by the gap in which a uniformly chosen arrival landed. The
-- common residual to the first visit is equal for the two permutations.
private def wait (g : Array ℕ) (r i : ℕ) := Id.run do
  let mut waiting := 1; let mut one := 0; let mut total := 0
  for j in List.range 28 do
    let next := waiting*(4-r)+one*r
    waiting := waiting*r; one := next
    total := 4*total+(waiting+one)*g[(i+j+1)%4]!
  return g[i]!*total
private def bill (g : Array ℕ) (r : ℕ) := ((List.range 4).map fun i => wait g r i).sum

example : bill #[1,3,1,3] 1<bill #[1,1,3,3] 1 ∧ bill #[1,1,3,3] 3<bill #[1,3,1,3] 3 := by decide
