/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.ExtensionData

/-! # Source catalogues and edge caps -/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

example : Steps c11 c15 5 3 26 := steps11To15
example : Steps c12 c15 5 2 26 := steps12To15
example : Steps c13 c16 5 2 33 := steps13To16
example : Steps c15 c20 6 4 44 := steps15To20
example : Steps c16 c20 6 3 44 := steps16To20
example : Steps c16 c21 6 4 51 := steps16To21
example (r : Array ℕ) (hr : r ∈ c16) : 64 ≤ arcs r := arcs16 r hr
example (r : Array ℕ) (hr : r ∈ c20) : arcs r = 88 := arcs20 r hr
example (r : Array ℕ) (hr : r ∈ c21) : arcs r = 102 := arcs21 r hr

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
