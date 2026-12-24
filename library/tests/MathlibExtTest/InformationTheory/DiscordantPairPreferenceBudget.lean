/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DiscordantPairPreferenceBudget
import Mathlib.Tactic

open InformationTheory Set

-- For the law (1/2,1/3,1/6), both pairs containing the lightest label need preference 4/15.
example : let a:ℝ:=1/2; let b:ℝ:=1/3; let c:ℝ:=1/6; let Z:=2*(a*b+a*c+b*c)
    ∃ u v w : ℝ, a*b*(1+u)+a*c*(1+v)=a*Z ∧ a*b*(1-u)+b*c*(1+w)=b*Z ∧
      a*c*(1-v)+b*c*(1-w)=c*Z ∧ u=1/5 ∧ v=4/15 ∧ w=4/15 := by
  intro a b c Z; have h:=discordant_pair_preference_budget a b c (by norm_num [a,b,c])
    (by norm_num [a,b,c])
  obtain ⟨u,v,w,ok,cost⟩:=h.1.1; have pin:=(h.2 u v w ok).mp cost.ge
  refine ⟨u,v,w,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2,?_⟩
  convert pin using 1 <;> norm_num [a,b,c]
