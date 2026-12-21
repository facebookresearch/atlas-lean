/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.Deadline
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MinSumSetCover.Deadline
import Mathlib.Tactic.IntervalCases

/-! A common cap on every cover position is not a cap on their sum. -/

namespace Cslib.Algorithms.Lean.MinSumSetCover.TestsDeadline

open MetaMathlibExt.Complexity.NPComplete.SetCover
private abbrev I : SetCoverInstance := (2,[[0],[1]],2)
example : SetCoverFeasible I := by
  refine ⟨[[0],[1]],List.Sublist.refl _,by decide,?_⟩
  intro x hx; change x < 2 at hx; interval_cases x <;> decide
private def check : IO Unit := do
  let sets : List (Finset ℕ) := [{0},{1}]
  unless (indexed sets {0,1} (fun _ => 1)).map Prod.fst == some 3 do throw (IO.userError "sum")
#eval check

end Cslib.Algorithms.Lean.MinSumSetCover.TestsDeadline
