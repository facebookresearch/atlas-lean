/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.F1OptimalTestThreshold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InformationTheory Finset Set

-- A fair label with a binary observation correct three quarters of the time.
-- Predicting the observed label yields the best population F1 score, three quarters.
example : let u := fun x : Bool => if x then (3/8:ℝ) else 1/8
    let v := fun x : Bool => if x then (1/8:ℝ) else 3/8
    IsGreatest {s : ℝ | ∃ a : Bool → ℝ, (∀ x, a x ∈ Icc (0:ℝ) 1) ∧
      (2*∑ x, u x*a x)/((∑ x,u x)+∑ x,(u x+v x)*a x)=s} (3/4) := by
  intro u v
  obtain ⟨c,_,unique,_,_,opt,_,_⟩ := f1_optimal_test_threshold u v
    (fun x => by cases x <;> norm_num [u]) (fun x => by cases x <;> norm_num [v])
    (by norm_num [u,v,Fintype.sum_bool]) (by norm_num [u,Fintype.sum_bool])
  have hc : (3/8:ℝ)=c := unique (3/8) (by norm_num [u,v,Fintype.sum_bool])
  rw [←hc,show (2:ℝ)*(3/8)=3/4 by norm_num] at opt
  exact opt

-- A genuine tie: the root is one third, the second cell sits exactly at the threshold and
-- the fourth cell has zero mass. Accepting the first cell, the tied cell with probability one
-- half, rejecting the third and anything on the fourth is optimal, with score two thirds.
example (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let u : Fin 4 → ℝ := ![2/9, 1/9, 0, 0]
    let v : Fin 4 → ℝ := ![1/9, 2/9, 1/3, 0]
    let a : Fin 4 → ℝ := ![1, 1/2, 0, t]
    (2*∑ x, u x*a x)/((∑ x,u x)+∑ x,(u x+v x)*a x) = 2/3 := by
  intro u v a
  obtain ⟨c,_,unique,_,_,_,iff,_⟩ := f1_optimal_test_threshold u v
    (fun x => by fin_cases x <;> norm_num [u]) (fun x => by fin_cases x <;> norm_num [v])
    (by norm_num [u,v,Fin.sum_univ_four]) (by norm_num [u,Fin.sum_univ_four])
  have hc : (1/3:ℝ)=c := unique (1/3) (by norm_num [u,v,Fin.sum_univ_four])
  subst hc
  have ha : ∀ x, a x ∈ Icc (0:ℝ) 1 := fun x => by fin_cases x <;> norm_num [a, ht.1, ht.2]
  have opt := (iff a ha).mpr (fun x => by fin_cases x <;> norm_num [u,v,a])
  beta_reduce at opt; rw [opt]; norm_num

-- In the same example, accepting the third cell with positive probability is not optimal.
example (a : Fin 4 → ℝ) (ha : ∀ x, a x ∈ Icc (0:ℝ) 1) (h2 : 0 < a 2) :
    let u : Fin 4 → ℝ := ![2/9, 1/9, 0, 0]
    let v : Fin 4 → ℝ := ![1/9, 2/9, 1/3, 0]
    (2*∑ x, u x*a x)/((∑ x,u x)+∑ x,(u x+v x)*a x) ≠ 2/3 := by
  intro u v
  obtain ⟨c,_,unique,_,_,_,iff,_⟩ := f1_optimal_test_threshold u v
    (fun x => by fin_cases x <;> norm_num [u]) (fun x => by fin_cases x <;> norm_num [v])
    (by norm_num [u,v,Fin.sum_univ_four]) (by norm_num [u,Fin.sum_univ_four])
  have hc : (1/3:ℝ)=c := unique (1/3) (by norm_num [u,v,Fin.sum_univ_four])
  subst hc
  intro h
  have := ((iff a ha).mp (by beta_reduce; rw [h]; norm_num) 2).2 (by norm_num [u,v])
  linarith
