/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoArmResponseOddsLift
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (u : ℝ) (p r : Fin 2 → ℝ) (pu : 0<u) (unit : ∑ i, p i = 1)
    (obs : ∀ i,0<p i ∧ r i∈Set.Ioo 0 1 ∧ (![1/8,1/4] : Fin 2 → ℝ) i=p i*r i ∧
      (![1/4,3/8] : Fin 2 → ℝ) i=p i*((1+u)*r i)/(u+r i)) :
    u=1/2 ∧ p 0=1/2 ∧ r 0=1/4 ∧ r 1=1/2 := by
  let a : Fin 2 → ℝ := ![1/8,1/4]; let b : Fin 2 → ℝ := ![1/4,3/8]
  obtain ⟨t,_,_,unique,all⟩ := two_arm_response_odds_lift a b 0
    (by intro i; fin_cases i <;> norm_num [a]) (by intro i; fin_cases i <;> norm_num [a,b])
    (by norm_num [b,Fin.sum_univ_succ]) (by intro i; fin_cases i <;> norm_num [a,b])
  have eq := (unique (1/2) ⟨by norm_num,by intro i; fin_cases i <;> norm_num [a,b]⟩).mp
    (by norm_num [a,b,Fin.sum_univ_succ]); subst t
  obtain ⟨h,pp,rr⟩ := (all u p r).mp ⟨pu,unit,obs⟩
  rw [pp,rr]; norm_num [a,b,h]
