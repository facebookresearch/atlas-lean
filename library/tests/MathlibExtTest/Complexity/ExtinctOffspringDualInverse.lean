/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExtinctOffspringDualInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : Fin 4 → ℝ) (q : ℝ) (pq : q∈Set.Ioc (0:ℝ) 1) (mass : ∑ i, p i = 1)
    (least : IsLeast {x : ℝ | 0≤x ∧ (∑ i,p i*x^(i:ℕ))=x} q)
    (data : ∀ i,(![3/5,3/10,0,1/10] : Fin 4 → ℝ) i=p i*q^(i:ℕ)/q) :
    (q=1 ∧ p 0=3/5) ∨ (q=1/2 ∧ p 3=2/5) := by
  let h := (![3/5,3/10,0,1/10] : Fin 4 → ℝ)
  obtain ⟨r,_,fixed,_,_,all⟩ := extinct_offspring_dual_inverse 3 h
    (by intro i; fin_cases i <;> norm_num [h]) (by norm_num [h,Fin.sum_univ_succ])
    (by norm_num [h,Fin.sum_univ_succ]) 3 (by decide) (by norm_num [h])
  have eq := (fixed 2 (by norm_num)).mp (by norm_num [h,Fin.sum_univ_succ]); subst r
  rcases (all p q pq).mp ⟨mass,data,least⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [h]
