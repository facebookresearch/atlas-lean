/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FilterOddsContraction
import Mathlib.Tactic

open Real InformationTheory

-- The unnormalized transition weights 1,4,4,1 give contraction 3/5,
-- attained at prior odds one even after a likelihood multiplier of three.
example : let F := fun x : ℝ => log 3+log (1+4*exp x)-log (4+1*exp x)
    |deriv F 0|=3/5 ∧ ∀ x y, |F x-F y| ≤ (3/5)*|x-y| := by
  intro F
  have h := filter_odds_contraction 1 4 4 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (log 3)
  have a := h.2.1; have b := h.2.2.2
  change |deriv F _|=_ at a; change ∀ x y, |F x-F y| ≤ _*|x-y| at b
  norm_num at a b; exact ⟨a,b⟩
