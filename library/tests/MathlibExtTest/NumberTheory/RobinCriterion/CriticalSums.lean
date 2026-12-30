/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.CriticalSums

/-! # Finite subsums of the critical weights under RH -/

namespace MetaMathlibExt.Robin

example (rh : RiemannHypothesis) (u : Finset Ordinate) : ∑ t ∈ u, xiMass t < 1 / 40 := by
  exact lt_of_le_of_lt ((xiMass_hasSum rh).summable.sum_le_tsum u
    (fun t _ => by unfold xiMass; positivity)) (xiMass_lt rh)

end MetaMathlibExt.Robin
