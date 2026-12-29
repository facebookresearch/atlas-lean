/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeNine.Search

/-! # Size-ordered neighborhood search -/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine

example : profile [(1, 1), (2, 3), (1, 4)] 2 3 = 5 := by decide

-- Rows may be repeated when the cut permits it.
example : batch #[0, 0] 3 2 1 2 (fun xs => decide (xs.length = 2)) 0 4 = true := by
  decide

example : batch #[0, 0] 3 2 1 2 (fun _ => false) 0 4 = false := by decide

example : Complete #[0, 0] 3 2 1 1 (fun _ => false) := by
  refine ⟨by decide, CoveredRange.join 2 ?_ ?_⟩ <;> apply CoveredRange.single <;> decide


end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate.ThreeNine
