/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LogGrowthCashReserve
import Mathlib.Tactic

open Finset Real InformationTheory

-- Odds 2 and 3/2 with probabilities 3/4 and 1/4: staking half on the first state
-- and retaining half in cash gives strictly more expected log growth than all cash.
example : let p : Fin 2 → ℝ := ![3/4,1/4]
    let o : Fin 2 → ℝ := ![2,3/2]
    let b := fun i => max 0 (p i-(1/2)/o i)
    0 < ∑ i,p i*log ((1/2)+o i*b i) := by
  intro p o b
  have h := log_growth_cash_reserve p o (1/2) (by norm_num)
    (by intro i; fin_cases i <;> norm_num [p]) (by intro i; fin_cases i <;> norm_num [o])
    (by norm_num [p,Fin.sum_univ_two]) (by norm_num [p,o,Fin.sum_univ_two])
  have ok : 0 ≤ (1:ℝ) ∧ (∀ i : Fin 2,0 ≤ (0:ℝ) ∧ 0<1+o i*0) ∧ 1+(∑ _i : Fin 2,(0:ℝ))=1 := by simp
  have le := h.1.2 ⟨1,fun _ => 0,ok,rfl⟩
  have neq := (h.2 1 (fun _ => 0) ok).2
  simp only [mul_zero,add_zero,log_one,sum_const_zero] at le neq
  refine lt_of_le_of_ne le ?_; intro eq
  have impossible := neq.mp eq 0; norm_num [p,o,b] at impossible
