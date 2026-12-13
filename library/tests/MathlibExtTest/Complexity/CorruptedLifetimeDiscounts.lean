/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CorruptedLifetimeDiscounts
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- A named four-discount record can arise via two different corruptions. Both
-- true mixtures agree at 1 and 2, not at 3 or 4. Choose one report from each.
example :
    let T := fun a b p t : ℝ => p*a/(t+a)+(1-p)*b/(t+b)
    let f := T 1 3 (1/11); let g := T 2 4 (6/11)
    let report := fun t => if t=(4:ℝ) then g t else f t
    f 1=report 1 ∧ f 2=report 2 ∧ f 3=report 3 ∧ f 4≠report 4 ∧
      g 1=report 1 ∧ g 2=report 2 ∧ g 3≠report 3 ∧ g 4=report 4 := by
  norm_num
