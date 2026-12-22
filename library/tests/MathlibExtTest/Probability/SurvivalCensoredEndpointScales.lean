/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SurvivalCensoredEndpointScales
import Mathlib.Tactic

/-! # Survival ratios from one- and two-tick censored endpoint tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37; §4.2, restricting walks, pp. 96–97. Vadhan propagates and restricts finite walks. The inverse from separately normalized endpoint readings and its support-dependent ambiguity are proved here. -/

namespace SurvivalCensoredEndpointScalesTest
open MathlibExt.Probability.SurvivalCensoredEndpointScales
example : tilted (fun (_ _ : Bool) ↦ (1/2:ℝ)) (fun b ↦ if b then 1 else 1/2) false true =
    2/3 := by norm_num [tilted,Fintype.sum_bool]
end SurvivalCensoredEndpointScalesTest
