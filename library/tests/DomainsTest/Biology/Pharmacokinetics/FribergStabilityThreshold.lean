/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Pharmacokinetics.FribergStabilityThreshold
import Mathlib.Tactic.NormNum

/-! # Checks of the Friberg feedback threshold -/

open Friberg

-- At the common-rate baseline the drug term acts only on the proliferating compartment.
example : field 2 3 (1 / 2) (1 / 4) (fun _ => 3) = ![-3 / 2, 0, 0, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [field]

-- The positive feedback 1/2 lies strictly inside the stability region.
example : (homeostaticMatrix 2 (1 / 2)).IsHurwitz := by
  apply (isHurwitz_iff (by norm_num) (by norm_num)).2
  unfold criticalGain
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

-- With MTT = 4 and critical gain, the conjugate imaginary pair is in the spectrum.
example : ∀ s ∈ ({-1, 1} : Set ℝ), (⟨0, s * (Real.sqrt 2 - 1)⟩ : ℂ) ∈
    spectrum ℂ ((homeostaticMatrix 1 criticalGain).map (algebraMap ℝ ℂ)) := by
  simpa using critical_pair (k := 1) (by norm_num)

-- The lower critical mode has a derivative as a complex-valued function of real gain.
example : ∃ r : ℝ → ℂ, r criticalGain = ⟨0, -(Real.sqrt 2 - 1)⟩ ∧
    ∃ v : ℂ, HasDerivAt r v criticalGain ∧ 0 < v.re := by
  obtain ⟨r, hr, _, v, hv, hre, _⟩ :=
    critical_crossing (k := 1) (by norm_num) (s := -1) (by simp)
  exact ⟨r, by simpa using hr, v, hv, hre⟩

-- The gain 7/10 from the case study gives a strictly growing linear mode, not just non-Hurwitz.
example : ∃ z ∈ spectrum ℂ ((homeostaticMatrix 2 (7 / 10)).map (algebraMap ℝ ℂ)), 0 < z.re := by
  apply exists_unstable_mode (by norm_num)
  unfold criticalGain
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
