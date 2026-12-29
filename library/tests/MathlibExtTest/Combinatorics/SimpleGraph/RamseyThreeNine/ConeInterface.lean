/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.ConeInterface

/-! # Minimum degree and relabeling -/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

example : lowDegree #[0, 1, 0] 1 = true := by decide
example : lowDegree #[0, 1, 2] 1 = false := by decide
example : leaf #[0] 2 [] [] [1] = true := by decide
example : leaf #[0] 1 [] [] [1] = false := by decide
example : leaf #[0] 1 [#[0, 1, 2]] [⟨[1], 0, #[0, 1, 2]⟩] [1] = true := by decide


end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
