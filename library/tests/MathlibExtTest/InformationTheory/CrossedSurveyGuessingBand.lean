/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CrossedSurveyGuessingBand
import Mathlib.Tactic

open InformationTheory Set

-- At flip probabilities 1/8 and 3/8, half yes in both arms and one quarter
-- disagreement permit prevalences up to 3/4, but none beyond it.
example (t : ℝ) : let m := fun q a b d g : ℝ => q*a+(1-q)*b+d+g/2
    (∃ a b c d f j : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ 0≤f ∧ 0≤j ∧ a+b+c+d+f+j=1 ∧
      m (1/8) a b d (f+j)=1/2 ∧ m (3/8) a b d (f+j)=1/2 ∧
      (13/32)*(a+b)+(f+j)/2=1/4 ∧ b+d+j=t) ↔ t∈Icc (1/4:ℝ) (3/4) := by
  intro m
  have h := crossed_survey_guessing_band (1/8) (3/8) (1/2) (1/2) (1/4) t
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · norm_num [m]
  · norm_num [abs_le,Set.mem_Icc]; intro _; constructor <;> intro a <;> linarith only [a]
