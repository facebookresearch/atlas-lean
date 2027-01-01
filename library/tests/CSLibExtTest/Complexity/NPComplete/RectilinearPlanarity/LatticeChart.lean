/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.LatticeChart

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : Axis ((0,2) : ℤ × ℤ) (-3,2) :=
  Goes.axis (i := 2) (by simp [Goes])

example : (2,3) ∈ Span (2,1) (2,4) 1 :=
  Or.inr (Or.inr ⟨by simp [Goes], by simp [Goes]⟩)

example {p : Plot ℕ} : Chart p.Edge p.atSite :=
  Plot.chart fun _ _ h => h

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
