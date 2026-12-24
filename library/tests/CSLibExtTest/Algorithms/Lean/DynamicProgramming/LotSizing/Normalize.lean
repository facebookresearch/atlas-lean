/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Normalize
import Mathlib.Algebra.Order.Field.Rat
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Normalize

/-! Reconstruction retains original periods and includes a zero-demand intermediate row. -/

namespace Cslib.Algorithms.Lean.LotSizing.TestsNormalize

private def check : IO Unit := do
  let b : Lot ℚ := ⟨⟨1,4,3,1⟩,[⟨0,9,2,2⟩,⟨2,8,1,0⟩]⟩
  unless actions [b] 0 == [(3,2),(0,2),(0,0)] && value [b] 0 == 19 do
    throw (IO.userError "depletion or holding bill")
#eval check

end Cslib.Algorithms.Lean.LotSizing.TestsNormalize
