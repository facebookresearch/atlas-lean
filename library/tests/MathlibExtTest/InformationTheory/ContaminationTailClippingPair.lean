/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ContaminationTailClippingPair
import Mathlib.Tactic

open InformationTheory Finset Set

-- These three-cell floors require adding mass to opposite tails. Their
-- normalizations force both cross-clipping levels to be exactly three fifths.
example : let a : Fin 3 → ℝ := ![1/2,1/5,1/10]
    let b : Fin 3 → ℝ := ![1/10,1/5,1/2]
    let P := fun i => max (a i) ((3/5)*b i); let Q := fun i => max (b i) ((3/5)*a i)
    let T := fun (f : Fin 3 → ℝ) t => ∑ i,if t<Q i/P i then f i else 0
    ∀ v w : Fin 3 → ℝ,(∀ i,a i≤v i ∧ b i≤w i) → (∑ i,v i)=1 → (∑ i,w i)=1 →
      ∀ t,T v t≤T P t ∧ T Q t≤T w t := by
  intro a b P Q T
  obtain ⟨l,li,h,hi,n,m,tail⟩ := contamination_tail_clipping_pair a b
    (by intro i; fin_cases i <;> norm_num [a]) (by intro i; fin_cases i <;> norm_num [b])
    (by norm_num [a,Fin.sum_univ_succ]) (by norm_num [b,Fin.sum_univ_succ])
    (by norm_num [a,b,Fin.sum_univ_succ])
  have el : l=3/5 := by norm_num [a,b,Fin.sum_univ_succ] at n; rcases li with ⟨z,u⟩
                        simp only [max_def] at n; split_ifs at n <;> linarith
  have eh : h=3/5 := by norm_num [a,b,Fin.sum_univ_succ] at m; rcases hi with ⟨z,u⟩
                        simp only [max_def] at m; split_ifs at m <;> linarith
  subst l; subst h; exact tail
