/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BudgetedBinaryAbstention
import Mathlib.Tactic

open InformationTheory Finset

-- Half of observations have posterior 1/10 and half 1/2. With rejection mass
-- at most 1/4, every two-stage randomized rule incurs at least 7/40 errors.
example (a v : Bool → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1) (hv : ∀ i, v i ∈ Set.Icc 0 1)
    (budget : (∑ i, (1/2:ℝ)*a i) ≤ 1/4) :
    let u := fun b : Bool => if b then (1/2:ℝ) else 1/10
    7/40 ≤ ∑ i, (1/2)*(1-a i)*((1-v i)*u i + v i*(1-u i)) := by
  intro u
  have h := budgeted_binary_abstention (fun _ : Bool => (1/2:ℝ)) u (by intros; norm_num)
    (by intro i; cases i <;> norm_num [u,Set.mem_Icc]) (1/2) (1/2) (by norm_num)
    ⟨by norm_num,by norm_num⟩
  apply le_trans _ (h.2.1.2 ⟨a,v,ha,hv,?_,rfl⟩)
  · norm_num [u,Fintype.sum_bool]
  · apply budget.trans; norm_num [u,Fintype.sum_bool]
