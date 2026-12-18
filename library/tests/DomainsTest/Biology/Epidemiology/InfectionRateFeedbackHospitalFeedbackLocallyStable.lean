/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.InfectionRateFeedbackHospitalFeedbackLocallyStable

/-! Tests of stability and componentwise convergence with hospital or ICU feedback active. -/

open Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.InfectionRateFeedback
open WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted

namespace DomainsTest.Biology.Epidemiology.InfectionRateFeedbackHospitalFeedbackLocallyStable

private noncomputable def slope (active : Bool) : ℝ := if active then 1 else 1 / 2

private noncomputable def controller (active : Bool) (x : ℝ) : ℝ := 1 + slope active * x

private def capacity (active : Bool) : ℝ := if active then 4 else 8

private theorem controller_diff (active : Bool) : ContDiff ℝ 1 (controller active) := by
  unfold controller
  fun_prop

private theorem controller_deriv (active : Bool) (x : ℝ) :
    deriv (controller active) x = slope active := by
  have h : HasDerivAt (fun y : ℝ => slope active * y) (slope active) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (slope active)
  exact (h.const_add 1).deriv

-- One type, unit recovery and discharge rates, with both totals strictly below capacity.
private theorem twoControllers (icu : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ I H T : ℝ → Unit → ℝ,
      IsHospitalSolution 2 1 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (controller (!icu)) (controller icu) (capacity (!icu)) (capacity icu) 5 I H T →
      (|I 0 () - 1| ≤ η ∧ |H 0 () - 1| ≤ η ∧ |T 0 () - 1| ≤ η) →
      (∀ t ≥ 0, |I t () - 1| ≤ ε ∧ |H t () - 1| ≤ ε ∧ |T t () - 1| ≤ ε) ∧
        Tendsto (fun t => I t ()) atTop (𝓝 1) ∧ Tendsto (fun t => H t ()) atTop (𝓝 1) ∧
          Tendsto (fun t => T t ()) atTop (𝓝 1) := by
  have hcap (active : Bool) : controller active (capacity active) = 5 := by
    cases active <;> norm_num [controller, capacity, slope]
  have hmin (active : Bool) (x : ℝ) : 1 / 2 ≤ deriv (controller active) x := by
    rw [controller_deriv]
    cases active <;> norm_num [slope]
  have hpos (active : Bool) : (1 : ℝ) ∈ Ioo 0 (capacity active) := by
    cases active <;> norm_num [capacity, mem_Ioo]
  have heq : IsHospitalEquilibrium 2 1 1 1 (fun _ : Unit => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (controller (!icu)) (controller icu) (capacity (!icu)) (capacity icu) 5
      (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
    constructor
    · intro i
      cases icu <;> norm_num [infectionField, hospitalRestriction, weightedInfected,
        meanActivity, controller, slope, capacity, max_def]
    · intro i
      norm_num [hospitalField]
    · intro i
      norm_num [icuField]
  have hcond : controller icu 1 < controller (!icu) 1 ∨
      (controller (!icu) 1 < controller icu 1 ∧
        (1 : ℝ) * deriv (controller icu) 1 * 1 /
          basicReproductionNumber 2 1 (fun _ : Unit => 1) (fun _ => 1) < 1 + 1) := by
    rw [controller_deriv]
    cases icu <;> norm_num [controller, slope, basicReproductionNumber, meanActivity,
      secondActivityMoment]
  obtain ⟨η, hη, h⟩ := hospitalFeedback_locallyStable (c := 1 / 2) (by norm_num)
    one_pos one_pos one_pos (fun _ => zero_le_one) (fun _ => zero_le_one)
    (by norm_num [meanActivity]) (by norm_num [secondActivityMoment])
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ => ⟨zero_le_one, le_rfl⟩)
    (controller_diff (!icu)).contDiffOn (controller_diff icu).contDiffOn
    (by simp [controller]) (by simp [controller]) (hcap (!icu)) (hcap icu)
    (by norm_num) (fun x _ => hmin (!icu) x) (fun x _ => hmin icu x)
    heq (by norm_num [weightedInfected]) (by simpa using hpos (!icu)) (by simpa using hpos icu)
    (by simpa using hcond) ε hε
  refine ⟨η, hη, fun I H T hs h0 => ?_⟩
  obtain ⟨hclose, hlim⟩ := h I H T hs (fun i => by cases i; exact h0)
  exact ⟨fun t ht => hclose t ht (), hlim ()⟩

/-- Hospital control dominates when the ICU controller has half its slope. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ I H T : ℝ → Unit → ℝ,
      IsHospitalSolution 2 1 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun x => 1 + 1 * x) (fun x => 1 + (1 / 2) * x) 4 8 5 I H T →
      (|I 0 () - 1| ≤ η ∧ |H 0 () - 1| ≤ η ∧ |T 0 () - 1| ≤ η) →
      (∀ t ≥ 0, |I t () - 1| ≤ ε ∧ |H t () - 1| ≤ ε ∧ |T t () - 1| ≤ ε) ∧
        Tendsto (fun t => I t ()) atTop (𝓝 1) ∧ Tendsto (fun t => H t ()) atTop (𝓝 1) ∧
          Tendsto (fun t => T t ()) atTop (𝓝 1) :=
  twoControllers false hε

/-- ICU control dominates and its gain satisfies the cubic stability condition. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ I H T : ℝ → Unit → ℝ,
      IsHospitalSolution 2 1 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun x => 1 + (1 / 2) * x) (fun x => 1 + 1 * x) 8 4 5 I H T →
      (|I 0 () - 1| ≤ η ∧ |H 0 () - 1| ≤ η ∧ |T 0 () - 1| ≤ η) →
      (∀ t ≥ 0, |I t () - 1| ≤ ε ∧ |H t () - 1| ≤ ε ∧ |T t () - 1| ≤ ε) ∧
        Tendsto (fun t => I t ()) atTop (𝓝 1) ∧ Tendsto (fun t => H t ()) atTop (𝓝 1) ∧
          Tendsto (fun t => T t ()) atTop (𝓝 1) :=
  twoControllers true hε

end DomainsTest.Biology.Epidemiology.InfectionRateFeedbackHospitalFeedbackLocallyStable
