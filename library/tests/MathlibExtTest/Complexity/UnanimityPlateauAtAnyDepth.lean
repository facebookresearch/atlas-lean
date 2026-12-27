/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnanimityPlateauAtAnyDepth
import Mathlib.Tactic

open Finset

-- Enumerate competence and adviser signal tickets at common denominator
-- eight. On the good type six tickets per verdict are correct; on the
-- bad type just one is correct. Count all-right and all-wrong paths.
example :
    let corr := fun n : ℕ => 4*6^n+1^n
    let wrong := fun n : ℕ => 4*2^n+7^n
    let improves := fun (i j : ℕ) => corr i*(corr j+wrong j)<corr j*(corr i+wrong i)
    improves 1 2 ∧ improves 2 3 ∧ improves 4 3 ∧ improves 5 4 := by decide
