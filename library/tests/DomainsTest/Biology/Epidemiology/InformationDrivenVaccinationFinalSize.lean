/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.InformationDrivenVaccinationFinalSize
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the information-driven final-size identities
-/

open Domains.Biology.Epidemiology.InformationVaccinationFinalSize
open WantedExt.Biology.InformationDrivenVaccinationFinalSizeWanted
open Set

private noncomputable def vaccinated (t : ℝ) : ℝ := 1 - Real.exp (-t) / 2

private lemma vaccinated_deriv (t : ℝ) : HasDerivAt vaccinated (1 - vaccinated t) t := by
  apply (((hasDerivAt_id t).neg.exp.div_const 2).const_sub 1).congr_deriv
  simp [vaccinated, neg_div]

-- With no infections, susceptibility stays at one. The discontinuous propensity is one at
-- the observed information index, and the root of level two is strictly below the final fraction.
example : (∀ t : ℝ, 0 ≤ t → 1 - vaccinated t = (1 / 2) * Real.exp (-t)) ∧
    ∃! x : ℝ, x ∈ Ioo 0 1 ∧ finalSizeFunction x = 2 := by
  let zero : ℝ → ℝ := fun _ => 0
  let p : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  have hzero (t : ℝ) := hasDerivAt_const t (0 : ℝ)
  have hone (t : ℝ) := hasDerivAt_const t (1 : ℝ)
  obtain ⟨hv, _, _, _, _, _, _, hroot⟩ := final_size_information_driven_vaccination
    4 1 (1 / 2) 1 (fun _ => 1) zero zero zero vaccinated zero zero id p
    (by norm_num) rfl (by norm_num [vaccinated]) (by simp) (by simp [zero])
    (by norm_num) (by norm_num) one_pos tendsto_const_nhds
    (by simp [zero]) (by simp [zero]) (by simp [zero]) (by simp [zero]) (by simp [zero])
    (by simp [p, zero]) (by simp [p, zero])
    (by
      change MeasureTheory.IntegrableOn (fun t => 4 * 1 * (1 - vaccinated t) * 0) (Ioi 0)
      simp)
    (by simp [zero])
    (fun t _ => by simpa [incidence, zero] using hone t)
    (fun t _ => by simpa [incidence, zero] using hzero t)
    (fun t _ => by simpa [zero] using hzero t) (fun t _ => by simpa [zero] using hzero t)
    (fun t _ => by simpa [p, zero] using vaccinated_deriv t)
  constructor
  · intro t ht
    have h := hv t ht
    norm_num [p, zero] at h ⊢
    exact h
  · have h := hroot 1 one_pos (by norm_num [finalSizeLevel])
    norm_num [finalSizeLevel] at h
    exact h

-- The left limit at one is not the value of the totalized quotient at one.
example : finalSizeFunction 1 = 0 := by simp [finalSizeFunction]
