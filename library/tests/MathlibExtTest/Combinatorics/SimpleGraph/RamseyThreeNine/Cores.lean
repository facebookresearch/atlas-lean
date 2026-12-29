/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.Cores

/-! # Catalogue sizes and row budgets -/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

example : c13.length = 1 ∧ c15.length = 8 ∧ c20.length = 15 ∧ c21.length = 4 := by decide
example (r : Array ℕ) (hr : r ∈ c20) : Blocked r 6 30 := blocked20 r hr
example (r : Array ℕ) (hr : r ∈ c21) : Blocked r 5 24 := blocked21 r hr


end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
