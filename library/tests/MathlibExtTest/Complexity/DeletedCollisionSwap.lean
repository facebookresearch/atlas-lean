/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DeletedCollisionSwap
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := (![8/15,1/15,2/15,4/15] : Fin 4 → ℚ)
    let q := (![1/15,8/15,2/15,4/15] : Fin 4 → ℚ)
    let collision := fun (w : Fin 4 → ℚ) i =>
      ∑ j : Fin 4,if j=i then 0 else (w j/(1-w i))^2
    (∀ i,collision p i=collision q i) ∧ p≠q ∧
      (∑ i,(p i)^2)=17/45 ∧ (∀ i : Fin 4,i≠0 → p i<17/45) := by
  intro p q collision; refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [collision,p,q,Fin.sum_univ_four]
  · intro e; have h := congrFun e 0; norm_num [p,q] at h
  · norm_num [p,Fin.sum_univ_four]
  · intro i; fin_cases i <;> norm_num [p]
