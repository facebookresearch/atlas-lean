/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DoubleStratumLossFairness
import Mathlib.Tactic

/-! # Two omitted strata of a balanced flat ticket pool

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan models finite uniform supports. The worst-pair stratified signing problem and its sharp order-statistic solution are proved here. -/

namespace DoubleStratumLossFairnessTest
open MathlibExt.InformationTheory.DoubleStratumLossFairness

example : safe 2 (fun _ ↦ 3) {1,2} 6 := by intro i j _ _ _; exact le_rfl

end DoubleStratumLossFairnessTest
