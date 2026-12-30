/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdFeedbackAttraction
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Tests for feedback attraction in the age-structured SIRD model

* A constant rate one in any model: the susceptibles and the infected of every class die out,
  so the removed counts fill the class.
* Two classes with mixed contacts, vaccinated at rate one in class `0` and at the squared
  infected count in class `1`: class `0` runs out of susceptibles and both infections die out.
* The infected count as the rate: it is negative at states outside the box, where the theorem
  does not ask for a sign, and it proves the infected counts tend to zero without asserting a value for the susceptible limit.
-/

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdFeedbackAttraction

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
open Filter Set Topology

/-- Two classes of size four. Each class meets both, recovery stops in class `0` and death stops
in class `1`. -/
private noncomputable def twoClasses : Parameters 2 where
  classes := Nat.succ_pos 1
  size _ := 4
  contact k j := if k = j then 4 else 1
  transmission := 1 / 2
  recovery k := if k = 0 then 0 else 1
  mortality k := if k = 0 then 1 else 0
  efficacy _ := 1 / 2
  size_pos _ := by norm_num
  contact_nonneg k j := by split <;> norm_num
  transmission_mem := by norm_num
  recovery_nonneg k := by split <;> norm_num
  mortality_nonneg k := by split <;> norm_num
  removal_pos k := by split <;> norm_num
  efficacy_mem _ := by norm_num

/-- Three susceptibles and one infected in class `0`; four susceptibles in class `1`. -/
private def start : State 2 := ((![3, 4], ![1, 0]), (0, 0))

private lemma start_mem : start ∈ twoClasses.box := by
  intro k
  fin_cases k <;> norm_num [start, twoClasses]

/-- Rate one in class `0` and the squared infected count in class `1`. -/
private def rate (y : State 2) (k : Fin 2) : ℝ := if k = 0 then 1 else y.1.2 1 ^ 2

private lemma locallyLipschitz_rate : LocallyLipschitz rate := by
  refine ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_pi.2 fun k => ?_)
  unfold rate
  split <;> fun_prop

private lemma rate_nonneg (y : State 2) (k : Fin 2) : 0 ≤ rate y k := by
  unfold rate
  split <;> positivity

-- The epidemic grows at first: the start is not an equilibrium, in either class.
example : 0 < twoClasses.slope start 0 ∧ 0 < twoClasses.slope start 1 := by
  norm_num [Parameters.slope, Parameters.force, Parameters.removal, twoClasses, start]

private lemma tendsto_susceptible {n : ℕ} {x : ℝ → State n} {y : State n}
    (h : Tendsto x atTop (𝓝 y)) (k : Fin n) : Tendsto (fun t => (x t).1.1 k) atTop (𝓝 (y.1.1 k)) :=
  tendsto_pi_nhds.1 h.fst_nhds.fst_nhds k

private lemma tendsto_infected {n : ℕ} {x : ℝ → State n} {y : State n}
    (h : Tendsto x atTop (𝓝 y)) (k : Fin n) : Tendsto (fun t => (x t).1.2 k) atTop (𝓝 (y.1.2 k)) :=
  tendsto_pi_nhds.1 h.fst_nhds.snd_nhds k

-- There is a trajectory on the half-line, along which the infections die out in both classes
-- and class `0` runs out of susceptibles.
example : ∃ x : ℝ → State 2, x 0 = start ∧ twoClasses.IsSolutionOn (rate ∘ x) x (Ici 0) ∧
    (∀ k, Tendsto (fun t => (x t).1.2 k) atTop (𝓝 0)) ∧
    Tendsto (fun t => (x t).1.1 0) atTop (𝓝 0) := by
  obtain ⟨⟨x, hx₀, hx⟩, h⟩ := sird_feedback_attraction twoClasses rate locallyLipschitz_rate
    (fun y _ => rate_nonneg y) start start_mem
  obtain ⟨y, -, hy, hlim⟩ := h x hx₀ hx
  have hzero : y.1.1 0 = 0 := by simpa [rate] using (hy 0).2
  exact ⟨x, hx₀, hx, fun k => (hy k).1 ▸ tendsto_infected hlim k,
    hzero ▸ tendsto_susceptible hlim 0⟩

-- In any model, vaccinating everyone at rate one empties the susceptible and infected
-- compartments, so recoveries and deaths together exhaust every class.
example {n : ℕ} (m : Parameters n) (x : ℝ → State n) (h₀ : x 0 ∈ m.box)
    (hx : m.IsSolutionOn (fun _ _ => 1) x (Ici 0)) (k : Fin n) :
    Tendsto (fun t => (x t).1.1 k) atTop (𝓝 0) ∧
      Tendsto (fun t => (x t).2.1 k + (x t).2.2 k) atTop (𝓝 (m.size k)) := by
  obtain ⟨y, hbox, hy, hlim⟩ := (sird_feedback_attraction m (fun _ _ => 1)
    (LocallyLipschitz.const _) (fun _ _ _ => zero_le_one) (x 0) h₀).2 x rfl hx
  have hS : y.1.1 k = 0 := by simpa using (hy k).2
  have hsum : y.2.1 k + y.2.2 k = m.size k := by
    have h := (hbox k).2.2.2.2
    rwa [hS, (hy k).1, zero_add, zero_add] at h
  exact ⟨hS ▸ tendsto_susceptible hlim k,
    hsum ▸ (tendsto_pi_nhds.1 hlim.snd_nhds.fst_nhds k).add
      (tendsto_pi_nhds.1 hlim.snd_nhds.snd_nhds k)⟩

-- The rate may be negative outside the box. Here it is the infected count itself.
example : (∃ y : State 2, y.1.2 0 < 0) ∧
    ∀ x : ℝ → State 2, x 0 = start →
      twoClasses.IsSolutionOn ((fun y : State 2 => y.1.2) ∘ x) x (Ici 0) →
      ∀ k, Tendsto (fun t => (x t).1.2 k) atTop (𝓝 0) := by
  refine ⟨⟨((0, fun _ => -1), (0, 0)), by norm_num⟩, fun x hx₀ hx k => ?_⟩
  have hθ : LocallyLipschitz fun y : State 2 => y.1.2 :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)
  obtain ⟨y, -, hy, hlim⟩ := (sird_feedback_attraction twoClasses (fun y => y.1.2) hθ
    (fun y hy k => (hy k).2.1) start start_mem).2 x hx₀ hx
  exact (hy k).1 ▸ tendsto_infected hlim k

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdFeedbackAttraction
