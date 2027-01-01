/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.DrawingChart

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (n : ℕ) : RectilinearPlanarityFeasible (n, []) :=
  Chart.feasible (p := fun _ => (0,0)) (by constructor <;> simp [Listed])

example (h : RectilinearPlanarityFeasible (2, [(0,1)])) :
    ∃ p : ℕ → ℕ × ℕ, Chart (Listed [(0,1)]) p :=
  (WellFormed.feasible_iff (i := (2, [(0,1)])) (by simp [WellFormed])).mp h

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
