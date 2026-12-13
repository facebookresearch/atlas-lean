/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NestedCollisionGateInverse
import Mathlib.Tactic

open InformationTheory Finset Set

-- These two normalized histograms pin down a half-strength gate even if the
-- competing label masses have not been sorted for the decoder.
example (q : Fin 3 → ℝ) (k : ℝ) (qp : ∀ i,0<q i) (qn : ∑ i,q i=1) (ki : k∈Ioo (0:ℝ) 1) :
    let R := fun t i => (1-t)*q i+t*(q i*(1-q i)/(1-∑ j,(q j)^2))
    R k=(![13/66,23/66,5/11] : Fin 3 → ℝ) → R (k^2)=![2/11,15/44,21/44] → k=1/2 := by
  intro R e f; let p : Fin 3 → ℝ := ![1/6,1/3,1/2]
  have z := nested_collision_gate_inverse p q (1/2) k (by intro i; fin_cases i <;> norm_num [p]) qp
    (by norm_num [p,Fin.sum_univ_three]) qn (by constructor <;> norm_num [p])
    (by constructor <;> norm_num) ki
  apply Eq.symm; apply And.right (z.mp ?_); constructor
  · change _=R k; rw [e]; funext i; fin_cases i <;> norm_num [p,Fin.sum_univ_three]
  · change _=R (k^2); rw [f]; funext i; fin_cases i <;> norm_num [p,Fin.sum_univ_three]
