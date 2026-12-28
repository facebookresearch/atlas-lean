/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ContaminatedTestingSeparation
import Mathlib.Tactic

open InformationTheory

-- Clean probabilities 1/5 and 4/5, each with 1/4 contamination. A rule of
-- guaranteed size 1/5 can guarantee power 3/10 and no higher power.
example : let m := fun t x y : ℝ => (1-t)*x+t*y
    let F := fun x y => (1-1/4)*m (1/5) x y+(1/4)*max x y
    let G := fun x y => (1-1/4)*m (4/5) x y+(1/4)*min x y
    IsGreatest {v | ∃ x ∈ Set.Icc (0:ℝ) 1,∃ y ∈ Set.Icc (0:ℝ) 1,F x y≤1/5 ∧ G x y=v} (3/10) := by
  intro m F G
  have h := (contaminated_testing_separation (1/5) (4/5) (1/4) (1/4) (1/5)
    (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num,by norm_num⟩
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩).2
  convert h using 1; norm_num
