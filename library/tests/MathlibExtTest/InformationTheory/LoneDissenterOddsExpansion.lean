/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LoneDissenterOddsExpansion
import Mathlib.Tactic

open InformationTheory

-- The middle label forces strict expansion over the binary exponent at every panel length.
example (n : ℕ) :
    let p : Fin 3 → ℝ := ![1/2,1/3,1/6]
    let q : Fin 3 → ℝ := fun _ => 1/3
    let c := fun (t : Fin 3 → ℝ) k => (n+3:ℝ)*t k^(n+2)*(1-t k)
    ((p 0/q 0)/(p 2/q 2))^(n+1) < (c p 0/c q 0)/(c p 2/c q 2) := by
  let p : Fin 3 → ℝ := ![1/2,1/3,1/6]
  let q : Fin 3 → ℝ := fun _ => 1/3
  have h := lone_dissenter_odds_expansion p q (fun i => by fin_cases i <;> norm_num [p])
    (fun i => by norm_num [q]) (by norm_num [p,Fin.sum_univ_succ])
    (by norm_num [q,Fin.sum_univ_succ]) 0 2 (fun i => by fin_cases i <;> norm_num [p,q])
    (fun i => by fin_cases i <;> norm_num [p,q]) (by norm_num [p,q]) 1 1
    (by norm_num) (by norm_num) n
  simp only [one_mul] at h
  exact lt_of_le_of_ne h.1 (fun e => by
    have b := h.2.mp e.symm 1
    exact (by decide : ¬((1 : Fin 3)=0 ∨ (1 : Fin 3)=2)) b)
