/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.NonadherentBolusDosingWorstExposure

/-! # Tests for the worst-case relative exposure of missed-dose protocols -/

open WantedExt.Biology.NonadherentBolusDosingWanted
open Domains.Biology.Biophysics.NonadherentBolusDosingWorstExposure
open scoped ENNReal

/-- When half of the drug survives an interval, the double dose can raise the exposure to `4/3` of
that of perfect adherence, and the triple dose to `12/7`. -/
example : worstExposure (1 / 2) (boost 1) = ENNReal.ofReal (4 / 3) ∧
    worstExposure (1 / 2) triple = ENNReal.ofReal (12 / 7) := by
  obtain ⟨-, -, hdouble, -, -, htriple, -⟩ :=
    worstExposure_missed_dose_protocols (α := 1 / 2) (by norm_num) (by norm_num)
  rw [hdouble, htriple]
  norm_num

/-- For the `1.5`-dose protocol both terms of the maximum occur: the worst case is `6/5` when a
quarter of the drug survives an interval, and `1` when three quarters do. -/
example : worstExposure (1 / 4) (boost (1 / 2)) = ENNReal.ofReal (6 / 5) ∧
    worstExposure (3 / 4) (boost (1 / 2)) = 1 := by
  obtain ⟨-, -, -, -, h₁, -⟩ :=
    worstExposure_missed_dose_protocols (α := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, h₂, -⟩ :=
    worstExposure_missed_dose_protocols (α := 3 / 4) (by norm_num) (by norm_num)
  rw [h₁, h₂]
  norm_num

/-- No adherence record raises the exposure of a single-dose patient above that of perfect
adherence. -/
example {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ξ : Adherence) : extendedExposure α single ξ ≤ 1 :=
  (worstExposure_missed_dose_protocols hα₀ hα₁).2.1 ▸ le_iSup (extendedExposure α single) ξ

/-- The triple dose has a strictly worse worst case than the double dose. -/
example {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    worstExposure α (boost 1) < worstExposure α triple := by
  obtain ⟨-, -, hdouble, -, -, htriple, -⟩ := worstExposure_missed_dose_protocols hα₀ hα₁
  rw [hdouble, htriple, ENNReal.ofReal_lt_ofReal_iff (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Under the all-dose protocol some adherence record exceeds any given finite exposure. -/
example {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (r : ℝ) :
    ∃ ξ, ENNReal.ofReal r < extendedExposure α allDose ξ :=
  iSup_eq_top.1 (worstExposure_missed_dose_protocols hα₀ hα₁).2.2.2.2.2.2 _ ENNReal.ofReal_lt_top

/-- A record without any dose has exposure `0` under every canonical boost protocol. -/
example (α b : ℝ) : extendedExposure α (boost b) (fun _ => false) = 0 := by
  simp [extendedExposure, dose, boost, memoryHistory]
