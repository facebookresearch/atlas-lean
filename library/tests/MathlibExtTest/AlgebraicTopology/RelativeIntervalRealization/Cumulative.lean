/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.Cumulative

open SSet.IntervalRealization

-- Collapsing an edge preserves every prefix up to its left endpoint.
example {n : ℕ} (p : Point (n + 1)) (k : Fin (n + 1)) (i : Fin (n + 2))
    (hi : i ≤ k.castSucc) :
    before (p.map (SimplexCategory.σ k)) i = before p i.castSucc := by
  rw [before_collapse, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr hi)]
