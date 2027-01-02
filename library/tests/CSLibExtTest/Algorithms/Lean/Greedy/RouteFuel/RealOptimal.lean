/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.RouteFuel.RealOptimal

/-! The rational minimum bounds the bill of every real schedule satisfying `Trip`
on the same route with the same capacity and initial stock. -/

namespace Cslib.Algorithms.Lean.RouteFuel.TestsRealOptimal

example {C f v : ℚ} {r qs} (h : solve C f r = some (v, qs)) {t : ℝ} {as : List ℝ}
    (ok : Trip (C : ℝ) (f : ℝ) (realRoute r) as t) : (v : ℝ) ≤ bill (realRoute r) as :=
  (real_optimal h).2.2 ⟨as,t,ok,rfl⟩

end Cslib.Algorithms.Lean.RouteFuel.TestsRealOptimal
