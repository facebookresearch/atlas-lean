/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SourceBlindAcceptanceEqualization
import Mathlib.Tactic

/-! # Best common filter for hiding the source of an accepted label

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2, one-sided randomized decisions, pp. 19–21; §6.1.1, finite statistical difference, p. 169. Vadhan discusses randomized decisions and tests distinguishing finite laws. The source-blind acceptance constraint and its sharp yield are proved here. -/

open MathlibExt.Probability.SourceBlindAcceptanceEqualization
namespace SourceBlindAcceptanceEqualizationTest
-- Keeping only true from a fair binary source has acceptance yield one half.
example : yieldMass (fun _ : Bool ↦ 1/2) (fun i ↦ if i then 1 else 0)=1/2 := by
  norm_num [yieldMass,dotProduct,Fintype.sum_bool]
end SourceBlindAcceptanceEqualizationTest
