/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ClampedEntropyProjection
import Mathlib.Tactic

open Finset Real InformationTheory

-- The entropy maximizer has both a binding floor and a binding cap. Moving mass
-- from the free coordinate to the floor coordinate strictly lowers entropy.
example : let l : Fin 3 → ℝ := ![1/2,1/10,1/10]
    let h : Fin 3 → ℝ := ![1,1/5,1]
    let q : Fin 3 → ℝ := ![3/5,1/5,1/5]
    let u := fun i => max (l i) (min (h i) (3/10))
    (∑ i, negMulLog (q i)) < ∑ i, negMulLog (u i) := by
  intro l h q u
  have c := clamped_entropy_projection l h (3/10) (by norm_num)
    (by intro i; fin_cases i <;> norm_num [l]) (by intro i; fin_cases i <;> norm_num [l,h])
    (by norm_num [l,h,Fin.sum_univ_three])
  have ok : (∀ i, q i ∈ Set.Icc (l i) (h i)) ∧ (∑ i,q i)=1 := by
    exact ⟨by intro i; fin_cases i <;> norm_num [q,l,h,Set.mem_Icc],
      by norm_num [q,Fin.sum_univ_three]⟩
  refine lt_of_le_of_ne (c.1.2 ⟨q,ok,rfl⟩) ?_; intro e
  have bad := congrFun ((c.2 q ok).2.2.mp e) 0
  norm_num [q,l,h] at bad
