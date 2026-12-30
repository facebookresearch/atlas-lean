/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FiniteDutyInformationYield
import Mathlib.Tactic

open Finset Real InformationTheory

-- For a fair idle law and a 3:1 active law the Pearson constant is 1/4. Half duty
-- has strictly lower yield than quarter duty, and a deficit no greater than 1/8 nat.
example : let p : Fin 2 → ℝ := fun _ => 1/2
    let q : Fin 2 → ℝ := ![3/4,1/4]
    let D := fun x y : Fin 2 → ℝ => ∑ i,x i*log (x i/y i)
    let m := fun (t : ℝ) i => (1-t)*p i+t*q i
    let Y := fun t : ℝ => ((1-t)*D p (m t)+t*D q (m t))/t
    Y (1/2)<Y (1/4) ∧ D q p-Y (1/2) ≤ 1/8 := by
  intro p q D m Y
  have h := finite_duty_information_yield p q (by intros; norm_num [p])
    (by intro i; fin_cases i <;> norm_num [q]) (by norm_num [p,Fin.sum_univ_two])
    (by norm_num [q,Fin.sum_univ_two]) (fun eq => by have := congrFun eq 0; norm_num [p,q] at this)
  have anti : StrictAntiOn Y (Set.Ioc (0:ℝ) 1) := h.2.1
  refine ⟨anti (show (1/4:ℝ) ∈ Set.Ioc 0 1 by norm_num [Set.mem_Ioc])
    (show (1/2:ℝ) ∈ Set.Ioc 0 1 by norm_num [Set.mem_Ioc]) (by norm_num),?_⟩
  have bound := (h.1 (1/2) ⟨by norm_num,by norm_num⟩).2.2
  convert bound using 1; norm_num [p,q,Fin.sum_univ_two]
