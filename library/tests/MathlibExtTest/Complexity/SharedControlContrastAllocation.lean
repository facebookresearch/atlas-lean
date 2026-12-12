/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedControlContrastAllocation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (s : ℝ) (x : Bool → ℝ) (ps : 0<s) (px : ∀ i,0<x i)
    (sum : s+(∑ i,x i)=1) (M : ℝ) (cap : ∀ i,1/s+(if i then 1 else 3)/x i≤M) :
    9≤M ∧ (9=M → s=1/3) := by
  let a := fun i : Bool => if i then (1:ℝ) else 3
  obtain ⟨z,hz,_,uniq,_,opt⟩ := shared_control_contrast_allocation a (fun _ => 1)
    (by intro i; cases i <;> norm_num [a]) (by simp) false (by simp) 1 zero_lt_one
  have e := (uniq (1/3) (by constructor <;> norm_num)).mp (by norm_num [a])
  have v := opt M s x ⟨ps,px,sum,by simpa [a] using cap⟩
  rw [←e] at v; norm_num [a] at v
  refine ⟨v.1,fun h => ?_⟩; have sh := (v.2.mp h).1; rw [←h] at sh; norm_num at sh; exact sh
