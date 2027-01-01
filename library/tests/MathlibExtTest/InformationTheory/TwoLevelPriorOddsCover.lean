/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoLevelPriorOddsCover
import Mathlib.Tactic

open InformationTheory

-- Square-root odds in [1,16] need corrections 2 and 8 to keep every posterior
-- error below or equal to one third with a choice independent of feature evidence.
example (a b : ℝ) (ha : a∈Set.Icc (1:ℝ) 16) (hb : b∈Set.Icc (1:ℝ) 16) (ab : a≤b)
    (good : ∀ x∈Set.Icc (1:ℝ) 16,∃ y∈({a,b}:Set ℝ),∀ r>0,
      |x^2*r/(1+x^2*r)-y^2*r/(1+y^2*r)|≤1/3) : a=2 ∧ b=8 := by
  have h := (two_level_prior_odds_cover 2 (by norm_num)).2.2 a (by convert ha using 1; norm_num)
    b (by convert hb using 1; norm_num) ab (1/3) (by convert good using 1; norm_num)
  convert h.2 (by norm_num) using 1; norm_num
