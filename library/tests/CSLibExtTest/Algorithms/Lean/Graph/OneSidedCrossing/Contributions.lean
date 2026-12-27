/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing.Contributions

/-! More expensive pair directions add their exact excess above the pairwise minimum. -/

namespace Cslib.Algorithms.Lean.OneSidedCrossing.TestsContributions

private def c (a b : ℕ) := if (a+1)%3 = b then 7 else 2
example : between c [0,1] [2] = 9 ∧ value c [0,1,2] = 16 := by decide
example : value (fun a b => min (c a b) (c b a)) [1,0,2] = 6 := by decide
example : value (fun a b => c a b - c b a) [0,1,2] = 10 := by decide

end Cslib.Algorithms.Lean.OneSidedCrossing.TestsContributions
