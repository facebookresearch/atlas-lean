/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PermutationMembershipAuditPrices
public meta import CSLibExt.Complexity.BooleanFunctions.PermutationMembershipAuditPrices

import Mathlib.Tactic
open PermAudit Finset
example : ¬cert (univ : Finset (Fin 2)) (fun _ _ => false) := by
  intro h; have e := h (Equiv.swap 0 1) (by simp) (by simp) 0; simp at e
-- With row prices 5, 2, 0, leaving rows zero and one free costs just one negative probe.
example (V : Finset (Fin 3)) : (1:ℚ) ≤
    (∑ j : Fin 3,if j ∈ V then (0:ℚ) else if j=0 then 5 else if j=1 then 2 else 0)+
      (V.card:ℚ)*(V.card-1 : ℚ)/2 := by
  let p := fun j : Fin 3 => (if j=0 then 5 else if j=1 then 2 else 0 : ℚ)
  let U : Finset (Fin 3) := {0,1}
  have min := (optimal p U).2 ⟨2,by norm_num [U],by norm_num [U],
    by intro i m; fin_cases i <;> norm_num [p,U] at *,
    by intro i m; fin_cases i <;> norm_num [p,U] at *⟩ V
  convert min using 1; norm_num [p,U,Fin.sum_univ_succ]
