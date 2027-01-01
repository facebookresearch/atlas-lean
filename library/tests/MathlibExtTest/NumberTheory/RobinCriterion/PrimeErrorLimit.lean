/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.PrimeErrorLimit
import MathlibExt.NumberTheory.RobinCriterion.Forward

/-! # Comparison via the initial least common multiple under RH -/

namespace MetaMathlibExt.Robin

example (rh : RiemannHypothesis) {x : ℝ} (hx : 1000 ≤ x) :
    primeError x ≤ 8 / Real.sqrt x :=
  primeError_of_robin (robin_of_rh rh) hx

end MetaMathlibExt.Robin
