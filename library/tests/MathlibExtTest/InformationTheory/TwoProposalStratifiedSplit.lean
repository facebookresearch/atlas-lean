/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoProposalStratifiedSplit
import Mathlib.Tactic

open Finset InformationTheory

-- For a total equal to the first sampling law, assigning everything to the first
-- draw is exact; splitting in proportion to the two sampling masses has positive risk.
example : let p : Fin 2 → ℝ := ![1/4,3/4]
    let q : Fin 2 → ℝ := ![3/4,1/4]
    let V := fun (r a : Fin 2 → ℝ) => ∑ i,r i*(a i/r i-(∑ j,a j))^2
    let R := fun h : Fin 2 → ℝ => V p h+V q (fun i => p i-h i)
    let b := fun i => p i*p i/(p i+q i)
    R p=0 ∧ R b>R p := by
  intro p q V R b
  have h := two_proposal_stratified_split p q p (by intro i; fin_cases i <;> norm_num [p])
    (by intro i; fin_cases i <;> norm_num [q]) (by norm_num [p,Fin.sum_univ_two])
    (by norm_num [q,Fin.sum_univ_two]) (fun e => by have bad := congrFun e 0; norm_num [p,q] at bad)
  let A := ∑ i,p i*q i/(p i+q i)
  let c := (2*(∑ i,b i)-(∑ i,p i))/(1-2*A)
  let u := fun i => b i+c*(p i*q i/(p i+q i))
  have cup : c=1 := by norm_num [A,c,b,p,q,Fin.sum_univ_two]
  have up : u=p := by funext i; fin_cases i <;> norm_num [u,b,cup,p,q]
  have ne := h.2.2; have le := (h.2.1 b).2.1
  change R b=R u ↔ c=0 at ne; change R u≤R b at le
  rw [up,cup] at ne; rw [up] at le
  exact ⟨by norm_num [R,V,p,q,Fin.sum_univ_two],
    lt_of_le_of_ne le (fun e => one_ne_zero (ne.mp e.symm))⟩
