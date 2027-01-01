/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonRefreshProductMass
import Mathlib.Tactic

/-! # Common output mass under products and postprocessing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition rows, pp. 35–37; §6.1.1, statistical difference, p. 169. Vadhan represents finite transitions and compares output laws. The universal refresh component, its product law and equality under pooling are proved here. -/

open MathlibExt.Probability.CommonRefreshProductMass
open MathlibExt.Analysis.Optimization.LowOrderValue
namespace CommonRefreshProductMassTest
-- A singleton input leaves all output probabilities available to the common component.
example : lovoMin (fun _ : Unit ↦ fun i : Bool ↦ if i then 2/3 else 1/3) true=2/3 := by
  simp [lovoMin]
end CommonRefreshProductMassTest
