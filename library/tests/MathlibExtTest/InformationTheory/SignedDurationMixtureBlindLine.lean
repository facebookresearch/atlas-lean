/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SignedDurationMixtureBlindLine
import Mathlib.Tactic

open InformationTheory

-- At mean failure counts (1,2) and (3,5), a nonuniform rival hides at every signed lag.
example : let p := fun _ : Fin 4 => (1/4:ℝ)
    let q := (![30/100,18/100,19/100,33/100] : Fin 4 → ℝ)
    let F := fun (w : Fin 4 → ℝ) (n : ℕ) =>
      ((1/2)^n*(w 0/5+w 1/7)+(2/3)^n*(w 2/6+w 3/8),
       (3/4)^n*(w 0/5+w 2/6)+(5/6)^n*(w 1/7+w 3/8))
    F q=F p ∧ (q 0+q 1)/2+(q 2+q 3)/3≠(p 0+p 1)/2+(p 2+p 3)/3 := by
  intro p q F
  have h := (signed_duration_mixture_blind_line 1 2 3 5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) p (fun _ => by norm_num [p])).1 q
  have eq := h.mpr (by refine ⟨1/100,?_⟩; funext i; fin_cases i <;> norm_num [p,q])
  refine ⟨?_,by norm_num [p,q]⟩
  funext n; have e := congrFun eq n
  norm_num [F] at e ⊢; exact e
