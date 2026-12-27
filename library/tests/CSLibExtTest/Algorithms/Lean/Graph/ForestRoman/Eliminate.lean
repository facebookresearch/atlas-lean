/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Eliminate
meta import CSLibExt.Algorithms.Lean.Graph.ForestRoman.Eliminate

/-! Empty and infeasible boundary menus must not acquire a zero-cost phantom solution. -/

namespace Cslib.Algorithms.Lean.ForestRoman.TestsEliminate

private def G : SimpleGraph ℕ := ⊥
private instance : DecidableRel G.Adj := fun _ _ => isFalse id
private def check : IO Unit := do
  let O := fun _ : ℕ => [(Mark.need,0)]
  unless (eliminate G 0 ∅ O).isSome && (eliminate G 1 {8} O).isNone &&
      (eliminate G 2 {8,11} O).isNone do throw (IO.userError "isolated needy zero")
#eval check

end Cslib.Algorithms.Lean.ForestRoman.TestsEliminate
