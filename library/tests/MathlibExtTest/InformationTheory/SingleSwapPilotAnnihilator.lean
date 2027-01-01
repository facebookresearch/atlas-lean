/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleSwapPilotAnnihilator
import Mathlib.Tactic

/-! # Calibrating an unknown single swap from pilot means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, indexed received words, pp. 132–134; §3.5.4, finite sampling, pp. 68–69. Vadhan describes coordinatewise word comparison and sampling. The transposition design criterion and explicit indistinguishable rates are proved here. -/

namespace SingleSwapPilotAnnihilatorTest
open MathlibExt.InformationTheory.SingleSwapPilotAnnihilator
example : drift (fun i j : Bool ↦ if i=j then 0 else 1/3)
    (fun i ↦ if i then 1 else 0) false = 1/3 := by
  norm_num [drift, WantedExt.Probability.DiscreteGaussianFreeField.laplacian,
    Fintype.sum_bool, SimpleGraph.top_adj]
end SingleSwapPilotAnnihilatorTest
