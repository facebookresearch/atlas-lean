/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ChartOrder

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : position ({9, 2, 5} : Finset ℕ) 2 < position ({9, 2, 5} : Finset ℕ) 9 :=
  position_strict _ (by simp) (by simp) (by decide)

example (n : ℕ) : position ∅ n = 0 := by simp [position]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
