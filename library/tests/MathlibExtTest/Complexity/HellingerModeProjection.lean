/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HellingerModeProjection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example :
    let p : Fin 4 → ℝ := fun i => (![1/5,2/5,2/5,4/5] : Fin 4 → ℝ) i ^ 2
    ∃ q : Fin 4 → ℝ, q 0=25/82 ∧ q 1=16/82 ∧ q 3=25/82 ∧
      ∀ s : Fin 4 → ℝ, (∀ i,0≤s i) → (∑ i,s i)=1 → (∀ i,s i≤s 0) →
        (∑ i,sqrt (p i)*sqrt (s i))≤∑ i,sqrt (p i)*sqrt (q i) := by
  intro p; obtain ⟨t,_,root,ok,value,opt⟩ := hellinger_mode_projection p 0
    (by intro i; fin_cases i <;> norm_num [p]) (by norm_num [p,Fin.sum_univ_succ])
  have eq := (root (1/2)).mp (by norm_num [p,Fin.sum_univ_succ,sqrt_sq_eq_abs]); subst t
  let v := fun i : Fin 4 => if i=0 then (1/2:ℝ) else min (sqrt (p i)) (1/2)
  let q := fun i => (v i/sqrt (∑ j,v j^2))^2
  refine ⟨q,?_,?_,?_,fun s nn one m => ?_⟩
  · norm_num [q,v,p,Fin.sum_univ_succ,sqrt_sq_eq_abs,div_pow]
  · norm_num [q,v,p,Fin.sum_univ_succ,sqrt_sq_eq_abs,div_pow]
  · norm_num [q,v,p,Fin.sum_univ_succ,sqrt_sq_eq_abs,div_pow]
  · exact ((opt s ⟨nn,one,m⟩).1).trans_eq value.symm
