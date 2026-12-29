/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoDrawUrnDivergences
import Mathlib.Tactic

open Finset InformationTheory

-- Three red balls and one blue. Color-level Pearson is 1/9 but TV is 1/8.
example : let p := fun b : Bool => if b then (3/4:ℝ) else 1/4
    let joint := fun i j => p i * (4*p j - if j=i then 1 else 0) / 3
    (∑ i, ∑ j, (joint i j-p i*p j)^2/(p i*p j)) = 1/9 ∧
      (∑ i, ∑ j, |joint i j-p i*p j|)/2 = 1/8 := by
  intro p joint
  have h := two_draw_urn_divergences 4 (by norm_num) p
    (by intro i; cases i <;> norm_num [p]) (by norm_num [p,Fintype.sum_bool])
  have mass : ∑ i, (p i)^2 = 5/8 := by norm_num [p,Fintype.sum_bool]
  rw [mass] at h
  rw [show (4:ℝ)-1=3 by norm_num] at h
  exact ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩
