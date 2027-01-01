/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DoubledParityProbeThreshold
import Mathlib.Tactic

open Finset
open scoped BigOperators
-- Positive joint tick counts on 3 by 4 sites. Enumerate the attenuation
-- using the actual integer exponent; one interior double-tick dose misses
-- the transfer, although a different dose separates it.
example :
    let a : Fin 3 → Fin 4 → ℚ := ![![4,5,1,6],![3,6,5,2],![5,1,6,4]]
    let b : Fin 3 → Fin 4 → ℚ := fun _ _ => 4
    let F := fun (w : Fin 3 → Fin 4 → ℚ) (k : ℕ) (t : ℚ) => ∑ i,∑ j,w i j*t^(k*i.val+j.val)
    (∀ i,(∑ j,a i j)=∑ j,b i j) ∧ (∀ j,(∑ i,a i j)=∑ i,b i j) ∧
      (∀ t,F a 1 t=F b 1 t) ∧ F a 2 (1/2)=F b 2 (1/2) ∧ F a 2 (1/3)≠F b 2 (1/3) := by
  intro a b F
  refine ⟨?_,?_,?_,by norm_num [a,b,F,Fin.sum_univ_succ],by norm_num [a,b,F,Fin.sum_univ_succ]⟩
  · intro i; fin_cases i <;> norm_num [a,b,Fin.sum_univ_succ]
  · intro j; fin_cases j <;> norm_num [a,b,Fin.sum_univ_succ]
  · intro t; norm_num [a,b,F,Fin.sum_univ_succ]; ring
