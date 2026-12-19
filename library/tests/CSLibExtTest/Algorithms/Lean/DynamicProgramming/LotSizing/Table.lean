/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Table
import Mathlib.Algebra.Order.Field.Rat
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Table

/-! There is one last-start trial per prefix period, with no extra setup on zero-demand lots. -/

namespace Cslib.Algorithms.Lean.LotSizing.TestsTable

private def check : IO Unit := do
  let ps : List (Period ℚ) := [⟨0,7,2,0⟩,⟨0,8,1,1⟩,⟨0,4,1,2⟩]
  unless (cuts ps).length==3 && ((table ps 3).getD 3 (0,[])).1==0 do
    throw (IO.userError "charged idle lot")
#eval check

end Cslib.Algorithms.Lean.LotSizing.TestsTable
