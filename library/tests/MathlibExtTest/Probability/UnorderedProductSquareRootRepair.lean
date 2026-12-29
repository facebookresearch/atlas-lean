/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnorderedProductSquareRootRepair
import Mathlib.Tactic

/-! # Stability after forgetting which source produced each symbol

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §6.1.1, Definition 6.2, p. 169. Vadhan uses statistical distance for finite sources. The effect of losing the order of two independent outputs is studied here. -/

namespace UnorderedProductSquareRootRepairTest
open MathlibExt.Probability.UnorderedProductSquareRootRepair

example : panel (fun b : Bool ↦ if b then 1 else 0) (fun _ ↦ 1/2) false true = 1/4 := by
  norm_num [panel]

end UnorderedProductSquareRootRepairTest
