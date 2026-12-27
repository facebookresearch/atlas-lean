/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ProposalFallbackFeasibility
import Mathlib.Tactic

open Finset InformationTheory

-- Swap the favored outcome between proposal and fallback. To produce a fair
-- output, every rule using the fallback one third of the time must accept the
-- second proposal symbol surely and the first with probability five ninths.
example : let p : Fin 2 → ℝ := ![3/4,1/4]
    let r : Fin 2 → ℝ := ![1/4,3/4]
    let fall := fun a : Fin 2 → ℝ => ∑ i,p i*(1-a i)
    let rule := fun a : Fin 2 → ℝ => (∀ i,a i ∈ Set.Icc 0 1) ∧ fall a=1/3 ∧
      ∀ i,p i*a i+fall a*r i=1/2
    ∃! a,rule a := by
  intro p r fall rule
  have h := proposal_fallback_feasibility p r (fun _ => 1/2)
    (by intro i; fin_cases i <;> norm_num [p]) (by intro i; fin_cases i <;> norm_num [r])
    (by norm_num [p,Fin.sum_univ_two]) (by norm_num [r,Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two])
  let f : Fin 2 → ℝ := ![5/9,1]
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro i; fin_cases i <;> norm_num [f,Set.mem_Icc]
  · norm_num [fall,p,f,Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [fall,p,r,f,Fin.sum_univ_two]
  · intro a ha; funext i; rw [h.2.1 (1/3) a ha i]; fin_cases i <;> norm_num [p,r,f]
