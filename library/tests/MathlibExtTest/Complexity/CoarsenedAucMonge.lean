/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoarsenedAucMonge
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun i : ℕ => (i+1:ℝ); let q := fun _ : ℕ => (1:ℝ)
    let loss := fun i j => p j*q i-(p i*q j+p j*q i)/2
    let W := fun a b => ∑ i∈Ico a b,∑ j∈Ico (i+1) b,loss i j
    W 0 4+W 1 3-W 0 3-W 1 4=3/2 := by
  intro p q loss W; have h := (coarsened_auc_monge p q (by simp [q])
    (by intro i j ij; simp only [p,q,div_one,add_lt_add_iff_right]; exact_mod_cast ij)).1
    0 1 3 4 (by decide) (by decide) (by decide)
  convert h using 1; norm_num [p,q,Finset.sum_Ico_succ_top]
