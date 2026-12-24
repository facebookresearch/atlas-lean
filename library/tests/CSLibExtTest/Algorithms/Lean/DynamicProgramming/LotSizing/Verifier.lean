/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Verifier
import Mathlib.Algebra.Order.Field.Rat
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Verifier

/-! An optimal non-ZIO competitor may exist; invalid data and invalid actions are separate. -/

namespace Cslib.Algorithms.Lean.LotSizing.TestsVerifier

private def check : IO Unit := do
  let ps : List (Period ℚ) := [⟨1,0,2,0⟩,⟨2,0,2,0⟩]
  let mixed : List (ℚ × ℚ) := [(2,1),(1,0)]
  unless replay false ps mixed 0 0 == some (0,6) && (solve ps).1==6 &&
      (replay true ps mixed 0 0).isNone && (replay false ps [(0,0)] 0 0).isNone do
    throw (IO.userError "wrong exchange quantifier or balance")
  let .error 1 := checked (ps.take 1 ++ [⟨0,-1,0,0⟩]) | throw (IO.userError "bad setup")
  -- A negative setup is invalid. Raw optimization and replay can still produce a bill.
  let invalid : List (Period ℚ) := [⟨1,-1,0,0⟩]
  let .error 0 := checked invalid | throw (IO.userError "negative setup must be rejected")
  unless (solve invalid).1 == -1 && replay true invalid [(1,0)] 0 0 == some (0,-1) do
    throw (IO.userError "replay is not input validation")
#eval check

end Cslib.Algorithms.Lean.LotSizing.TestsVerifier
