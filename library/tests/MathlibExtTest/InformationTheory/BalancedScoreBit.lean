/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BalancedScoreBit
import Mathlib.Tactic

open Finset InformationTheory

-- Half the mass is at the score median, so the advertised probability at that
-- atom is genuinely fractional. The best information is one (out of two before release).
example : let w : Fin 3 → ℝ := ![1/4,1/2,1/4]
    let s : Fin 3 → ℝ := ![-2,0,2]
    let ok := fun f : Fin 3 → ℝ => (∀ i,f i ∈ Set.Icc 0 1) ∧ (∑ i,w i*f i)=1/2
    let d := fun f : Fin 3 → ℝ => ∑ i,w i*s i*f i
    IsGreatest {x | ∃ f,ok f ∧ 4*(d f)^2=x} 1 := by
  intro w s ok d
  have h := balanced_score_bit w s 0 (by intro i; fin_cases i <;> norm_num [w])
    (by norm_num [w,Fin.sum_univ_three]) (by norm_num [w,s,Fin.sum_univ_three])
    (by norm_num [w,s,Fin.sum_univ_three]) (by norm_num [w,s,Fin.sum_univ_three])
  convert h.2.2 using 1; norm_num [w,s,Fin.sum_univ_three]
