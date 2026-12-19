/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Obstruction
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Obstruction

/-! The three distinct pair rows on three columns cannot all be consecutive. -/

namespace Cslib.Algorithms.Lean.ConsecutiveOnes.TestsObstruction

private def check : IO Unit := do
  let rs : List (Finset (Fin 3)) := [{0,1},{1,2},{0,2}]
  unless checkDead rs (dead rs) && !checkDead rs {Finset.univ} &&
      !checkDead ([{0,1}] : List (Finset (Fin 3))) (dead [{0,1}]) do
    throw (IO.userError "false obstruction or missing closed branch")
#eval check

end Cslib.Algorithms.Lean.ConsecutiveOnes.TestsObstruction
