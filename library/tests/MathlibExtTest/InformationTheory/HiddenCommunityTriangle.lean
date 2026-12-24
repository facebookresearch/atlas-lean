/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HiddenCommunityTriangle
import Mathlib.Tactic

open Finset InformationTheory

-- Even perfectly deterministic within/between edges hide dependence from all
-- two-edge marginals, while the full eight-pattern variation distance is one half.
example : let P := fun i j k : Bool => (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      (if decide (a=b) = i then (1:ℝ) else 0) * (if decide (b=c) = j then 1 else 0) *
        (if decide (c=a) = k then 1 else 0))/8
    (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, |P i j k-1/8|)/2 = 1/2 ∧
      (∑ k : Bool, P true true k) = 1/4 := by
  intro P
  let mass := fun (t : ℝ) (e : Bool) => if e then t else 1-t
  let row := fun (a b : Bool) => mass (if a=b then 1 else 0)
  let law := fun i j k => (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    row a b i * row b c j * row c a k)/8
  have same (i j k : Bool) : P i j k = law i j k := by
    cases i <;> cases j <;> cases k <;> norm_num [P,law,row,mass,Fintype.sum_bool]
  have h := hidden_community_triangle 1 0
  have half (i : Bool) : mass ((1+0)/2) i = 1/2 := by cases i <;> norm_num [mass]
  have v := h.2.2
  change (∑ i, ∑ j, ∑ k, |law i j k - mass _ i * mass _ j * mass _ k|)/2 = _ at v
  simp_rw [half] at v
  have pair := (h.2.1 true true).1
  change (∑ k, law true true k) = mass _ true * mass _ true at pair
  simp_rw [same]; constructor
  · convert v using 1 <;> norm_num
  · rw [pair,half]; norm_num
