/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Choices
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.Choices

/-! Charges are on requests. Free slots, a full miss, and zero capacity are distinct. -/

namespace Cslib.Algorithms.Lean.WeightedPaging.TestsChoices
open Cslib.Algorithms.Lean.OfflineCaching

private def w (p : ℕ) := p+3
example : charge w (.miss 2 (some 7)) = 5 ∧ charge w (.hit 7) = 0 := by decide
example : bill (fun _ : ℕ => 1) [.miss 4 none,.hit 4,.miss 7 (some 4)] = 2 := by decide
private def check : IO Unit := do
  unless (choices 2 [7,9] 4).length == 2 && choices 0 ([] : List ℕ) 4 == [(.miss 4 none,[])] do
    throw (IO.userError "wrong victim menu")
#eval check

end Cslib.Algorithms.Lean.WeightedPaging.TestsChoices
