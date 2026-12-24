/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.FirstCover

/-! First positions are one-based. Reusing a set does not reset the first hit. -/

namespace Cslib.Algorithms.Lean.MinSumSetCover.TestsFirstCover

private def F (j : ℕ) : Finset ℕ := if j = 20 then {2,4} else {7}
private def steps (j : ℕ) := if j = 20 then 0 else 3
example : firstHit F steps 4 [9,20,20] = some (20,3) := by decide
example : firstHit F (fun _ => 1) 4 [9,20,20] = some (20,2) := by decide
example : firstHit F steps 0 [9,20] = none ∧ elapsed F steps 0 [9,20] = 3 := by decide

end Cslib.Algorithms.Lean.MinSumSetCover.TestsFirstCover
