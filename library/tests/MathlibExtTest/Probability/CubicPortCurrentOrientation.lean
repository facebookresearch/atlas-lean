/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CubicPortCurrentOrientation
import Mathlib.Tactic

/-! # Lost current directions at sparse walk junctions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan represents walks using directed transitions. The absolute-current observation, trivalent rigidity and its four-port obstruction are derived here. -/

namespace CubicPortCurrentOrientationTest
open MathlibExt.Probability.CubicPortCurrentOrientation

example : balanced (fun _ : Unit ↦ Finset.univ) (fun _ (_ : Bool) ↦ 1)
    (fun i ↦ if i then 2 else -2) := by
  intro v; norm_num [Fintype.sum_bool]

end CubicPortCurrentOrientationTest
