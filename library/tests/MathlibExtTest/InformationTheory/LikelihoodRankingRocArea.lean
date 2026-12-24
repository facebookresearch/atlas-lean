/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LikelihoodRankingRocArea
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- The optimal area is 3/4. Giving the two atoms equal scores loses a quarter of the area.
example : let p := fun x : Bool => if x then (3/4:ℝ) else 1/4
    let q := fun x : Bool => if x then (1/4:ℝ) else 3/4
    let A := fun s : Bool → ℝ => ∑ i,∑ j, p i*q j*
      (if s j < s i then 1 else if s i < s j then 0 else 1/2)
    IsGreatest (Set.range A) (3/4) ∧ A (fun _ => 0) = 1/2 := by
  intro p q A
  have h := likelihood_ranking_roc_area p q (fun i => by cases i <;> norm_num [p])
    (fun i => by cases i <;> norm_num [q]) (by norm_num [p,Fintype.sum_bool])
    (by norm_num [q,Fintype.sum_bool])
  have g := h.2.2.2.1
  change IsGreatest (Set.range A) _ at g
  norm_num [p,q,Fintype.sum_bool] at g
  exact ⟨g,by norm_num [A,p,q,Fintype.sum_bool]⟩
