/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairedFrailtyBlindAges
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Evaluate six named rate classes directly. All ages are in units of log 2.
-- The unequal-age surveys with total ages three and five show independence; the errors
-- at totals two, four and six alternate in sign. Every cell stays strictly positive.
example :
    let w := fun i j : Fin 6 => (1/36:ℚ)+(if i.val/2=j.val/2 then
      (if i=j then 1 else -1)*(![1/8388608,-17/131072,1/128] : Fin 3 → ℚ) ⟨i.val/2,by omega⟩ else 0)
    let v := fun (i : Fin 6) (n : ℕ) => (1/2:ℚ)^((i.val+1)*n)
    let D := fun n m => ∑ i : Fin 6,∑ j : Fin 6,(w i j-1/36)*v i n*v j m
    (∀ i j,0<w i j) ∧ D 1 2=0 ∧ D 2 3=0 ∧ 0<D 1 1 ∧ D 2 2<0 ∧ 0<D 3 3 := by
  intro w v D; refine ⟨?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [w]
  · norm_num [D,v,w,Fin.sum_univ_succ]
