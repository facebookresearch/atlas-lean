/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GroupedAbsoluteDistanceRange
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := fun _ : Bool => (1/2:ℝ); let l := fun i : Bool => if i then (2:ℝ) else 0
    let h := fun i : Bool => if i then (4:ℝ) else 1
    let m := fun i : Bool => if i then (3:ℝ) else 1/2
    ∃ q x : Bool → Bool → ℝ,(∀ i,(∀ k,0≤q i k) ∧ (∑ k,q i k)=1 ∧
      (∀ k,x i k∈Set.Icc (l i) (h i)) ∧ (∑ k,q i k*x i k)=m i) ∧
      (∑ i,∑ j,p i*p j*(∑ k,∑ a,q i k*q j a*|x i k-x j a|))=3/2 := by
  intro p l h m
  have v := grouped_absolute_distance_range p l h m (fun i => by cases i <;> norm_num [l,h])
    (fun i => by cases i <;> constructor <;> norm_num [m,l,h])
    (fun i j e => by cases i <;> cases j <;> norm_num [l,h] at *; exact (by decide : ¬true < false) e)
  exact v.2 (3/2) (by constructor <;> norm_num [p,l,h,m,Fintype.sum_bool])
