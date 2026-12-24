/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AffineSwapProbeComponents
import Mathlib.Tactic

/-! # Affine identity audits by coordinate transpositions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, polynomial identity testing, pp. 13–14. Vadhan tests polynomial identities by evaluation. The restricted transposition design and complete description of its blind directions are proved here. -/

open MathlibExt.Combinatorics.AffineSwapProbeComponents
namespace AffineSwapProbeComponentsTest
-- Swapping the two entries changes the selected coordinate of this rational linear form.
example : score (0:ℚ) (fun i : Bool ↦ if i then 1 else 0)
    ((fun i ↦ if i then 3 else 5) ∘ Equiv.swap true false)=5 := by
  norm_num [score,Fintype.sum_bool]
end AffineSwapProbeComponentsTest
