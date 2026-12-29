/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AnonymousThresholdSpacingContraction
import Mathlib.Tactic

open InformationTheory

-- When both bits arrive in five elevenths of trials, anonymity forces spacing below 1/10.
example : let both:=fun m d : ℝ=>((m-d)^3+(2*d)^3+(1-m-d)^3)/12
    let risk:=fun m d : ℝ=>let v:=m*(1-m)
      (5/11)*both m d+(1-5/11)*(1/12-(v-d^2)^2/(4*v))
    ∃ u∈Set.Ioo (1/20:ℝ) (1/10),risk (1/2) u<risk (1/2) (1/10) := by
  intro both risk; obtain ⟨k,kb,u,ub,sk,_,law⟩:=anonymous_threshold_spacing_contraction (5/11)
    (by constructor <;> norm_num)
  have fact : (k-1/10)*(15*k+25/2)=0 := by nlinarith only [sk]
  have kk : k=1/10 := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (by linarith [kb.1]))
  rw [kk] at ub; have w:=law (1/2) (by constructor <;> norm_num) (1/10)
    (by constructor <;> norm_num) false
  refine ⟨u,⟨by linarith [ub.1],ub.2⟩,lt_of_le_of_ne w.1 ?_⟩
  intro eq; have same:=(w.2.mp eq.symm).2; change 1/10=u at same; linarith [ub.2]
