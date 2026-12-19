/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VaccineConfidenceSIRS

/-!
# Tests for the confidence threshold in the SIRS model

With basic reproduction number two, the critical coverage is one half. We test both sides
of this threshold as well as the restriction on the fully vaccinated equilibrium.
-/

open Domains.Biology.Epidemiology.VaccineConfidenceSIRS

namespace DomainsTest.Biology.Epidemiology.VaccineConfidenceSIRS

private noncomputable def model (κ : ℝ) (h : 0 < κ) : Params :=
  ⟨2, 1, 2, 3, κ, by norm_num, one_pos, by norm_num, by norm_num, h⟩

example : reproductionNumber (model (1 / 2) (by norm_num)) 1 = 2 := by
  rw [(equilibria_and_global_stability _).1]
  norm_num [model]

-- At the threshold stability includes equality, but the endemic branch does not.
example : let p := model (1 / 2) (by norm_num)
    GloballyAsymptoticallyStable p (diseaseFree p) ∧
      ¬ ∃ x ∈ admissible p, field p x = 0 ∧ 0 < x 1 := by
  intro p
  refine ⟨(stable_iff p).mpr (by norm_num [p, model]), ?_⟩
  rintro ⟨x, hx⟩
  have h := ((endemic_iff p x).mp hx).1
  norm_num [p, model] at h

-- Below the threshold the endemic ratio I/R is two, not its reciprocal.
example : let p := model (1 / 4) (by norm_num)
    let x : State := ![1 / 2, 1 / 6, 1 / 12, 1 / 4]
    x ∈ admissible p ∧ field p x = 0 ∧ 0 < x 1 ∧
      ¬ GloballyAsymptoticallyStable p (diseaseFree p) := by
  intro p x
  have hx : x = endemic p := by
    funext i
    fin_cases i <;> norm_num [x, endemic, p, model]
  obtain ⟨hm, he, hi⟩ := (endemic_iff p x).mpr
    ⟨by norm_num [p, model], hx⟩
  exact ⟨hm, he, hi, by rw [stable_iff]; norm_num [p, model]⟩

-- The extra zero of the vector field is outside the simplex cut when confidence is low.
example : let p := model (1 / 2) (by norm_num)
    let x : State := ![0, 0, 0, 1]
    field p x = 0 ∧ x ∉ admissible p := by
  intro p x
  constructor
  · funext i
    fin_cases i <;> simp [field, x]
  · norm_num [admissible, p, model, x]

-- Confidence can exceed one, but the disease-free coverage cannot.
example : let p := model (3 / 2) (by norm_num)
    diseaseFree p = ![0, 0, 0, 1] ∧ GloballyAsymptoticallyStable p (diseaseFree p) := by
  intro p
  constructor
  · norm_num [diseaseFree, p, model, min_def]
  · rw [stable_iff]
    norm_num [p, model]

end DomainsTest.Biology.Epidemiology.VaccineConfidenceSIRS
