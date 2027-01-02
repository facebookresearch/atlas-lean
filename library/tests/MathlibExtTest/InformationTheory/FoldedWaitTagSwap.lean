/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FoldedWaitTagSwap
import Mathlib.Tactic

open InformationTheory Set MeasureTheory

-- A quarter-turn with reliabilities 2/3 and 1/2 admits a distinct labeling
-- with reversed reliabilities and gap 3/4, including the observed tag.
example : let J := fun (n : ℕ) (s : ℝ) => ∫ t in (0:ℝ)..s,((1-2*t)^n-(2*t-1)^n)
    let F := fun a b d : ℝ => let C := (1-a)*(1-b); let k := a*b/(1-C); let h := min d (1-d)
      (C,k*J 1 h,k*J 3 h,a*(1-b+b*d)/(1-C))
    F (2/3) (1/2) (1/4)=F (1/2) (2/3) (3/4) := by
  intro J F
  apply (folded_wait_tag_swap (2/3) (1/2) (1/4) (1/2) (2/3) (3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
  right; norm_num
