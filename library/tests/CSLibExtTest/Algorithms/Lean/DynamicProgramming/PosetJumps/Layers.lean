/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.PosetJumps.Layers
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.PosetJumps.Layers

/-! Equal-cost prefixes of the same ideal need not have equal future costs. -/

namespace Cslib.Algorithms.Lean.PosetJumps.LayersTests

open FinPoset.JumpNumber

private abbrev a : Finset ℕ := {0}
private abbrev b : Finset ℕ := {1}
private abbrev c : Finset ℕ := {0,2}

example : jumps [a,b] = jumps [b,a] ∧ jumps [a,b,c] = 2 ∧ jumps [b,a,c] = 1 := by decide

private def check : IO Unit := do
  let rs := layer [a,b,c] 2
  unless rs.lookup ({a,b},some a) == some (1,[b,a]) &&
      rs.lookup ({a,b},some b) == some (1,[a,b]) do throw (IO.userError "endpoint states merged")
  unless (rs.lookup ({b,c},some c)).isNone do throw (IO.userError "not a lower set")

#eval check

end Cslib.Algorithms.Lean.PosetJumps.LayersTests
