/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedAlphabetContrast
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p : Fin 3 → ℝ := ![1/2,1/4,1/4]; let q : Fin 3 → ℝ := ![1/4,3/8,3/8]
    ¬∃ f : Fin 3 → ℝ, ((∑ i,p i*f i)=0 ∧ (∑ i,p i*f i^2)=1) ∧
      ((∑ i,q i*f i)=0 ∧ (∑ i,q i*f i^2)=1) := by
  intro p q ex
  have th := (shared_alphabet_contrast p q (by intro i; fin_cases i <;> norm_num [p])
    (by norm_num [p,Fin.sum_univ_succ]) (by norm_num [q,Fin.sum_univ_succ])).1.mp ex
  rcases th with ⟨i,h⟩|⟨_,i,j,ne,ilt,jlt⟩
  · fin_cases i <;> norm_num [p,q] at h
  · fin_cases i <;> fin_cases j <;> norm_num [p,q] at *

example :
    let p := fun _ : Fin 5 => (1/5:ℝ); let q : Fin 5 → ℝ := ![1/10,1/10,1/4,1/4,3/10]
    ∃ (f : Fin 5 → ℝ) (c : ℝ) (S : Finset (Fin 5)), ((∑ i,p i*f i)=0 ∧ (∑ i,p i*f i^2)=1) ∧
      ((∑ i,q i*f i)=0 ∧ (∑ i,q i*f i^2)=1) ∧ S.card≤4 ∧ ∀ i∉S,f i=c := by
  intro p q; apply (shared_alphabet_contrast p q (by norm_num [p])
    (by norm_num [p]) (by norm_num [q,Fin.sum_univ_succ])).2
  exact Or.inr ⟨⟨2,3,by decide,by norm_num [p,q],by norm_num [p,q]⟩,
    ⟨0,1,by decide,by norm_num [p,q],by norm_num [p,q]⟩⟩
