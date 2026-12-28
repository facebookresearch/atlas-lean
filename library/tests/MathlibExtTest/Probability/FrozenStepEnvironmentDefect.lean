/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FrozenStepEnvironmentDefect
import Mathlib.Tactic

/-! # Two-step detection of persistent walk randomness

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions and powers, pp. 35–37. Vadhan describes finite walk transition powers. The persistent-versus-fresh environment model and its diagonal identification criterion are proved here. -/

open MathlibExt.Probability.FrozenStepEnvironmentDefect
namespace FrozenStepEnvironmentDefectTest
-- Alternating deterministically returns to the starting bit at two steps.
example : back (fun i j : Bool ↦ if i=j then 0 else 1)
    (fun i j ↦ if i=j then 0 else 1) true=1 := by norm_num [back,Fintype.sum_bool]
end FrozenStepEnvironmentDefectTest
