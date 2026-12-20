/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Table
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Table

/-! A two-column row inside three columns has four admissible permutations. -/

namespace Cslib.Algorithms.Lean.ConsecutiveOnes.TestsTable

private def check : IO Unit := do
  let rs : List (Finset (Fin 3)) := [{0,2}]
  unless count (build rs 3) Finset.univ == 4 && (keys 3 2).length == 3 do
    throw (IO.userError "subset counts")
#eval check

end Cslib.Algorithms.Lean.ConsecutiveOnes.TestsTable
