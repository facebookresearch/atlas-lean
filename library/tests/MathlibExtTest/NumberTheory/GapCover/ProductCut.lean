/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.ProductCut
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover

-- Two binary coordinates of equal unit weight.
example : ∑ s : Bool → Bool, (∑ i, if s i then (1 : ℝ) else 0) = 4 := by
  simpa [Fintype.sum_bool, show (2 : ℝ) * 2 = 4 by norm_num] using
    product_first_moment (A := fun _ : Bool => Bool) (fun _ _ => 1)
      (fun _ b => if b then 1 else 0)

example (T : ℝ) (hT : 0 < T) (S : Finset (Bool → Bool))
    (h : ∀ s ∉ S, T ≤ ∑ i, if s i then (1 : ℝ) else 0) :
    1 - 1 / T ≤ ∑ _s ∈ S, (1 / 4 : ℝ) := by
  have h' := product_cut_lower (A := fun _ : Bool => Bool) (fun _ _ => 1 / 2)
    (fun _ b => if b then 1 else 0) (fun _ => 0) (fun _ => 0) (fun _ => 1 / 2)
    (by intros; split <;> norm_num) (by simp) (by intro i; norm_num [Fintype.sum_bool])
    (by intro i; norm_num [Fintype.sum_bool]) (by intro i; norm_num [Fintype.sum_bool])
    hT S h
  norm_num [Fintype.sum_bool, Fintype.prod_bool] at h' ⊢
  exact h'
