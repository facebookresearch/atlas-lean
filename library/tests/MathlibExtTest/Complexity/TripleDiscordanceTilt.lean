/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TripleDiscordanceTilt
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let P := fun t : ℝ => 1-(1+t^3)/((1+t/2)*(1+t)*(1+2*t))
    P 1=7/9 ∧ ∀ t>0,P t≤7/9 ∧ (P t=7/9 ↔ t=1) := by
  intro P
  obtain ⟨h,ph,_,_,root,opt⟩ := triple_discordance_tilt (1/2) 1 2 (by norm_num) (by norm_num) (by norm_num)
  have z : (h-1)*(h+1)^3=0 := by linear_combination (2/7)*root
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (pow_ne_zero 3 (by linarith only [ph] : h+1≠0)))
  subst h; have atOne : P 1=7/9 := by norm_num [P]
  refine ⟨atOne,fun t pt => ?_⟩; have v := opt t pt
  have norm z : 1- (1+(1/2:ℝ)*1*2*z^3)/((1+(1/2)*z)*(1+1*z)*(1+2*z))=P z := by dsimp only [P]; ring
  have l := v.1; have h := v.2.1
  dsimp only at l h; rw [norm t,norm 1,atOne] at l h; exact ⟨l,h⟩
