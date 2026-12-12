/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedDutyBinaryReconstruction
import Mathlib.Tactic

open Finset InformationTheory

-- Three equally weighted levels -2,-1,3 use a one with probability 1/3.
-- Assigning it to the upper singleton gives minimum distortion 1/6.
example : let x : Fin 3 → ℝ := ![-2,-1,3]
    let p := fun _ : Fin 3 => (1/3:ℝ)
    let ok := fun e : Fin 3 → ℝ => (∀ i,e i ∈ Set.Icc 0 1) ∧ (∑ i,p i*e i)=1/3
    let risk := fun (e : Fin 3 → ℝ) (a b : ℝ) => ∑ i,p i*(e i*(x i-a)^2+(1-e i)*(x i-b)^2)
    IsLeast {v | ∃ e,ok e ∧ ∃ a b,risk e a b=v} (1/6) := by
  intro x p ok risk
  let lo : Fin 3 → ℝ := ![1,0,0]; let hi : Fin 3 → ℝ := ![0,0,1]
  have h := fixed_duty_binary_reconstruction p x (by intros; norm_num [p])
    (by norm_num [p,Fin.sum_univ_succ]) (by norm_num [p,x,Fin.sum_univ_succ])
    (1/3) (by constructor <;> norm_num) lo hi
    ⟨by intro i; fin_cases i <;> norm_num [lo,Set.mem_Icc], by norm_num [lo,p,Fin.sum_univ_succ]⟩
    ⟨by intro i; fin_cases i <;> norm_num [hi,Set.mem_Icc], by norm_num [hi,p,Fin.sum_univ_succ]⟩
    (-2) 3 (by intro i; fin_cases i <;> norm_num [lo,x])
    (by intro i; fin_cases i <;> norm_num [hi,x])
  convert h.1 using 1; norm_num [p,x,lo,hi,Fin.sum_univ_succ]
