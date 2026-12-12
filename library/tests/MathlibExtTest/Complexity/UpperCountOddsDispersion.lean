/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UpperCountOddsDispersion
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : Fin 3 → ℝ) (hp : ∀ i, p i ∈ Set.Ioo 0 1) (ne : p 0 ≠ p 1) :
    let w := fun (S : Finset (Fin 3)) => (1/2:ℝ)*∏ i,if i∈S then 1-p i else p i
    let A := w ∅
    let B := ∑ i,w {i}
    let C := (∑ i,∑ j∈univ.erase i,w {i,j})/2
    0<2*(B/(3*A))^2-2*C/(3*A) := by
  intro w A B C
  obtain ⟨_,_,ss,_,eq,_⟩ := upper_count_odds_dispersion (by decide : 3≤Fintype.card (Fin 3))
    p hp (1/2) (by constructor <;> norm_num)
  let v := 2*(B/(3*A))^2-2*C/(3*A)
  have no : v≠0 := by
    intro h; have t := eq.mp (by norm_num [v,A,B,C,w] at h ⊢; exact h); exact ne ((t 0).trans (t 1).symm)
  have nn := sum_nonneg (s := univ) (fun i _ => sq_nonneg ((1-p i)/p i-B/(3*A)))
  change 0<v; apply (show 0≤v from ?_).lt_of_ne no.symm
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at ss
  change (∑ i,((1-p i)/p i-B/(3*A))^2)=3*v at ss; linarith only [ss,nn]
