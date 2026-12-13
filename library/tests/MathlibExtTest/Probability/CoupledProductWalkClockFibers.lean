/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoupledProductWalkClockFibers
import Mathlib.Tactic

/-! # Clock dependence in product-walk observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3, tensor product walks, pp. 106–107. Vadhan describes independent walks on a tensor product. The hidden correlated update model and classification of indistinguishable clocks are proved here. -/

namespace CoupledProductWalkClockFibersTest
open MathlibExt.Probability.CoupledProductWalkClockFibers
example : joint (fun _ _ : Bool ↦ (1/2:ℝ)) (fun _ _ : Bool ↦ (1/2:ℝ))
    (1/2) (1/2) (1/3) false true false true=1/12 := by norm_num [joint,Matrix.one_apply]
end CoupledProductWalkClockFibersTest
