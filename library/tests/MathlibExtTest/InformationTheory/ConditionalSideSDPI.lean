/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConditionalSideSDPI

open InformationTheory Real Finset

-- A fair-output channel discards A, so its contraction factor is zero even with B retained.
example := conditional_side_sdpi (fun _ : Bool => (1 : ℝ) / 2)
  (fun b i : Bool => if i = b then 3 / 4 else 1 / 4)
  (fun _ i x : Bool => if x = i then 2 / 3 else 1 / 3) (fun _ _ _ : Bool => 1 / 2) 0
  ⟨by norm_num, by norm_num⟩ (by intro b; cases b <;> constructor <;> simp <;> norm_num)
  (by intro _ i; cases i <;> constructor <;> simp <;> norm_num)
  (by intros; constructor <;> norm_num) (by
    intro b f g hf hg
    simp only [← sum_mul, hf.2, hg.2, one_mul]; norm_num)
