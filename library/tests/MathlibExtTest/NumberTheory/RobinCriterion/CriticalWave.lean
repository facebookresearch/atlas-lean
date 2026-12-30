/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.CriticalWave

/-! # The critical series at one under RH -/

namespace MetaMathlibExt.Robin

example (rh : RiemannHypothesis) :
    criticalWave 1 = Real.eulerMascheroniConstant - Real.log (4 * Real.pi) + 2 := by
  simp only [criticalWave, waveTerm, Real.log_one, zero_mul, Real.cos_zero, Real.sqrt_one,
    div_one, mul_one, tsum_mul_left, (xiMass_hasSum rh).tsum_eq]
  ring

end MetaMathlibExt.Robin
