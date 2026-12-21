/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Reduction
meta import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Reduction

/-! Backtracking restores both original row choices, not the sum at the parent. -/

namespace Cslib.Algorithms.Lean.ForestRoman.TestsReduction

private def check : IO Unit := do
  let p : Cell := (.need,3); let c : Cell := (.two,7)
  let g (i : ℕ) : Cell := if i=8 then (.settled,10) else (.one,29)
  let f := restore 11 8 true [(p,c)] g
  unless f 8 == p && f 11 == c && f 30 == (.one,29) do throw (IO.userError "wrong backtrack")
#eval check

end Cslib.Algorithms.Lean.ForestRoman.TestsReduction
