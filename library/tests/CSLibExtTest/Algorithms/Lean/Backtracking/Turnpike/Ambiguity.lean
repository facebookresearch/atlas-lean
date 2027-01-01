/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Ambiguity
meta import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Ambiguity

/-! Four normalized solutions give two genuinely distinct reflection classes. -/

namespace Cslib.Algorithms.Lean.Turnpike.TestsAmbiguity

private def check : IO Unit := do
  let D : Multiset ℕ := ([17,16,13,12,11,10,9,8,7,6,5,4,3,2,1] : List ℕ)
  unless (reconstruct 6 D).card == 4 && (representatives 6 D).card == 2 do
    throw (IO.userError "unexpected uniqueness or duplicate placement history")
#eval check

end Cslib.Algorithms.Lean.Turnpike.TestsAmbiguity
