/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Search
meta import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Search

/-! A residual occurrence can be used no more than once, and a midpoint is tried only once. -/

namespace Cslib.Algorithms.Lean.Turnpike.TestsSearch

private def check : IO Unit := do
  let S : Finset ℤ := {0,8}
  unless complete 8 1 S ({4,4} : Multiset ℕ) == {{0,4,8}} &&
      (complete 8 1 S ({4,3} : Multiset ℕ)) == ∅ do throw (IO.userError "midpoint")
  unless complete 8 0 S 0 == {S} && (complete 8 0 S ({2} : Multiset ℕ)) == ∅ do
    throw (IO.userError "surplus remaining distance")
#eval check

end Cslib.Algorithms.Lean.Turnpike.TestsSearch
