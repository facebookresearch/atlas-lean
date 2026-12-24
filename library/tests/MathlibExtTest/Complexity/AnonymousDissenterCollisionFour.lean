/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AnonymousDissenterCollisionFour
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Five-voter counterexample: even individual unsigned dissenter weights
-- agree, as do the two signed totals and the unanimity ratio. Both
-- products of odds are one, so no common normalization is being hidden.
example :
    let a : Fin 5 → ℚ := ![13/12,9/8,8/5,12/19,95/117]; let b := fun i => (a i)⁻¹
    (∏ i,a i)=1 ∧ (∏ i,b i)=1 ∧ (∑ i,a i)=∑ i,b i ∧
      (∀ i,a i+1/a i=b i+1/b i) ∧ ∀ i,b i≠a 4 := by
  intro a b; refine ⟨by norm_num [a,Fin.prod_univ_succ],by norm_num [a,b,Fin.prod_univ_succ],
    by norm_num [a,b,Fin.sum_univ_succ],?_,?_⟩
  · intro i; fin_cases i <;> norm_num [a,b]
  · intro i; fin_cases i <;> norm_num [a,b]
