/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.SmoothedFormula

/-! # The two series at the left endpoint under RH -/

namespace MetaMathlibExt.Robin

example (rh : RiemannHypothesis) :
    criticalWave 1 + gammaTail 1 = 1 + Real.eulerMascheroniConstant := by
  rw [← mangoldtMean_eq rh le_rfl, mangoldtMean]
  norm_num [show Finset.Ioc 0 1 = ({1} : Finset ℕ) by decide]

end MetaMathlibExt.Robin
