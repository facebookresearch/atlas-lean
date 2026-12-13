/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PooledRefundBalancedTags
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Simulate the actual random tag and the two-name agreement device,
-- not the reduced summary. The sources are four-site laws in eighths
-- or sixteenths. Pure pooling conceals the changed source; mixed pooling
-- exposes it despite the new payment efficiency.
example :
    let s := fun (x : ℚ) (i : Fin 4) => (1+(if i.val<2 then x else -x))/4
    let tag := fun x t i => ((1+t)/2)*s x i+((1-t)/2)*s (-x) i
    let pay := fun x (h : ℚ) (m : Fin 4 → ℕ) =>
      ∑ i,∑ j,if m i=m j then h*s x i*s (-x) j else 0
    let x : ℚ := 1/4; let y : ℚ := 1/2
    (∀ i,tag x 1 i=tag y (1/2) i) ∧
      pay x (4/5) Fin.val=pay y 1 Fin.val ∧
      pay x (4/5) (fun i => i.val/2)=pay y 1 (fun i => i.val/2) ∧
      pay x (4/5) (fun i => i.val%2)<pay y 1 (fun i => i.val%2) := by
  intro s tag pay x y; refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [tag,s,x,y]
  all_goals norm_num [pay,s,x,y,Fin.sum_univ_succ]
