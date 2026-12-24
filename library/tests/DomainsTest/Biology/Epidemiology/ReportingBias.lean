/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ReportingBias

/-!
# Three-day examples of reporting bias

These examples compare constant reporting with a change in either direction just after day one.
-/

namespace DomainsTest.Biology.Epidemiology.ReportingBias

open Finset WantedExt.Biology.ThinnedPoissonRenewalWanted
open scoped NNReal

private noncomputable def estimate (k : ℕ) (p : ℕ → ℝ≥0) (M q : ℕ → ℝ) : ℝ :=
  (∑ t ∈ Icc 1 3, M t / q t) / ∑ t ∈ Icc 1 3, reportedExposure k p M q t

private def step (a b : ℝ) (t : ℕ) : ℝ := if t ≤ 1 then a else b

-- Constant half-reporting cancels even when the lag distribution is not concentrated at one.
example : estimate 2 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1 / 2) = 6 / 5 := by
  have h := (naiveReproductionNumberBias 3 2 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1 / 2)
    (by norm_num [sum_Icc_succ_top]) (by norm_num) (by norm_num)
    (by norm_num [sum_Icc_succ_top, reportedExposure])
    (by norm_num [sum_Icc_succ_top, reportedExposure])).1 (fun _ _ => rfl)
  calc
    _ = estimate 2 (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1) := by
      simpa only [estimate, div_one] using h.symm
    _ = 6 / 5 := by norm_num [estimate, sum_Icc_succ_top, reportedExposure]

-- With one observation each day, the endpoint term is three and both strict cases apply.
private lemma flat_change {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let raw := estimate 1 (fun _ => 1) (fun _ => 1) (fun _ => 1)
    let corrected := estimate 1 (fun _ => 1) (fun _ => 1) (step a b)
    corrected - raw = (1 - b / a) * 3 / (3 * (b / a * 2 + 1)) ∧
      (a < b → corrected < raw) ∧ (b < a → raw < corrected) := by
  have afterDay : Ioc 1 (3 : ℕ) = {2, 3} := by decide
  have beforeDay : Icc 0 (1 : ℕ) = {0, 1} := by decide
  have middle : Ioo 1 (3 : ℕ) = {2} := by decide
  have hq (t : ℕ) : 0 < step a b t := by unfold step; split <;> assumption
  obtain ⟨hdiff, hsign, _⟩ := ((naiveReproductionNumberBias 3 1 (fun _ => 1) (fun _ => 1)
    (step a b) (by simp) (by norm_num) (fun t _ => hq t)
    (by norm_num [sum_Icc_succ_top, reportedExposure])
    (by norm_num [sum_Icc_succ_top, reportedExposure, step]; positivity)).2 rfl).2 1 a b (by decide)
    (by decide) (fun _ _ => rfl)
  constructor
  · norm_num [afterDay, beforeDay, middle] at hdiff
    simpa [estimate] using hdiff
  · simpa only [estimate, div_one] using hsign (by norm_num [afterDay])

-- Improving reporting gives a negative difference; reversing the change makes it positive.
example :
    let R := estimate 1 (fun _ => 1) (fun _ => 1)
    R (step (1 / 2) 1) - R (fun _ => 1) = -(1 / 5) ∧ R (step (1 / 2) 1) < R (fun _ => 1) ∧
      R (step 1 (1 / 2)) - R (fun _ => 1) = 1 / 4 ∧ R (fun _ => 1) < R (step 1 (1 / 2)) := by
  have up := flat_change (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  have down := flat_change (a := 1) (b := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨by norm_num at up ⊢; exact up.1, up.2.1 (by norm_num),
    by norm_num at down ⊢; exact down.1, down.2.2 (by norm_num)⟩

-- Both estimates are defined: interior observations are positive, but neither endpoint is.
example :
    let M := fun t : ℕ => if t = 1 ∨ t = 2 then (1 : ℝ) else 0
    estimate 1 (fun _ => 1) M (step (1 / 2) 1) = estimate 1 (fun _ => 1) M (fun _ => 1) := by
  intro M
  have h := ((naiveReproductionNumberBias 3 1 (fun _ => 1) M (step (1 / 2) 1)
    (by simp) (by intro t _; dsimp [M]; split <;> norm_num)
    (by intro t _; unfold step; split <;> norm_num)
    (by norm_num [sum_Icc_succ_top, reportedExposure]; norm_num [M])
    (by norm_num [sum_Icc_succ_top, reportedExposure, step]; norm_num [M])).2
    rfl).2 1 (1 / 2) 1 (by decide) (by decide) (fun _ _ => rfl)
  simpa only [estimate, div_one] using h.2.2 (by norm_num [M])

end DomainsTest.Biology.Epidemiology.ReportingBias
