/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialPilotVotePooling
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- At variance ratio four to one, the three-vote hard decision has risk
-- 164/125, exceeding the fractional-vote risk 16/15.
example : let p := ∫ x in Ioi (0:ℝ),(1/(1:ℝ))*exp (-x/1)*exp (-x/4)
    let hard := 1*(3*p^2-2*p^3)+4*(1-(3*p^2-2*p^3))
    hard=164/125 ∧ (16:ℝ)/15<hard := by
  intro p hard
  have e := (exponential_pilot_vote_pooling 1 4 (by norm_num) (by norm_num)).2.2.2.1
  change hard=_ at e; norm_num at e
  exact ⟨e,by rw [e]; norm_num⟩
