/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.MRProfileLikelihood
import Mathlib.Tactic.NormNum

open ErrorsInVariables MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

-- The score may have a root that is not a maximizer: the slope zero is a strict minimum here.
example : profileScore (fun _ : Unit => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) 0 = 0 ∧
    ¬ IsProfileLikelihoodEstimate (fun _ : Unit => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) 0 := by
  constructor
  · norm_num [profileScore, profileScoreTerm]
  · intro h
    have h1 := isMaxOn_univ_iff.mp h 1
    norm_num [profileLogLikelihood, profileLogTerm] at h1

-- With no exposure error and one informative instrument, the exact maximizing slope is 3/2.
example (b : ℝ) : IsProfileLikelihoodEstimate (fun _ : Unit => 2) (fun _ => 3) 0
    (fun _ => 4) b ↔ b = 3 / 2 := by
  have h := isProfileLikelihoodEstimate_zero_iff (fun _ : Unit => 2) (fun _ => 3)
    (fun _ => 2) b (fun _ => by norm_num) ⟨(), by norm_num⟩
  norm_num [ivw, ivwWeight] at h ⊢
  exact h

-- Without an informative exposure, uniqueness need not hold even with positive outcome variance.
example (b : ℝ) : IsProfileLikelihoodEstimate (fun _ : Unit => 0) (fun _ => 3) 0
    (fun _ => 4) b := by
  apply isMaxOn_univ_iff.mpr
  intro c
  simp [profileLogLikelihood, profileLogTerm]
