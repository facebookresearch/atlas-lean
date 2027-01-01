/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OneQuestionNoisyIdentification
import Mathlib.Tactic

open Finset InformationTheory

-- At masses 1/2, 1/3, 1/6 and crossover 1/5 the optimal success is 2/3.
-- At crossover 9/20 the received bit cannot improve on the prior mode.
example : let p : Fin 3 → ℝ := ![1/2,1/3,1/6]
    let row := fun d : Fin 3 → ℝ => (∀ i,0≤d i) ∧ (∑ i,d i)=1
    let V := fun e z : ℝ => ∃ f u v : Fin 3 → ℝ,(∀ i,f i ∈ Set.Icc 0 1) ∧ row u ∧ row v ∧
      (∑ i,p i*((1-(e+(1-2*e)*f i))*u i+(e+(1-2*e)*f i)*v i))=z
    IsGreatest {z | V (1/5) z} (2/3) ∧ IsGreatest {z | V (9/20) z} (1/2) := by
  intro p row V
  have h (e : ℝ) (he : e ∈ Set.Icc 0 (1/2)) := (one_question_noisy_identification p
    (by intro i; fin_cases i <;> norm_num [p]) 0 1 (by decide)
    (by intro i; fin_cases i <;> norm_num [p])
    (by intro i hi; fin_cases i <;> norm_num [p] at *) e he).1
  constructor
  · convert h (1/5) ⟨by norm_num,by norm_num⟩ using 1; norm_num [p]
  · convert h (9/20) ⟨by norm_num,by norm_num⟩ using 1; norm_num [p]
