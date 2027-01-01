/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TimeSinceImmunizationSIR.Campaign
import Domains.Biology.Epidemiology.TimeSinceImmunizationSIR.HostAge
import Domains.Biology.Epidemiology.TimeSinceImmunizationSIR.Permanent
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for permanent immunity, moving windows and transfers between age classes -/

noncomputable section

namespace DomainsTest.Biology.Epidemiology.TimeSinceImmunizationSIR.Extensions

open Domains.Biology.Epidemiology TimeSinceImmunizationSIR Set MeasureTheory

-- One unit of initial recovered mass, translated to ages in `(t,t+1]`.
private def recovered : Trajectory 0 :=
  ⟨0, 0, fun t => (Ioc t (t + 1)).indicator (fun _ => 1), 0⟩

private theorem noExpiry : IsInfiniteRecoverySolution 1 1 1 0 4 recovered := by
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, ?_⟩
  · simp
  · exact (hasDerivWithinAt_const t (Icc (0 : ℝ) 4) (0 : ℝ)).congr_deriv (by simp [recovered])
  · exact (hasDerivWithinAt_const t (Icc (0 : ℝ) 4) (0 : ℝ)).congr_deriv (by simp [recovered])
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro t ht _
    simp [recovered, indicator_of_notMem, not_lt.mpr ht.le]
  · intro t τ _ _ _
    simp
  · intro t τ h _ _ _ _ _
    have he : τ ∈ Ioc t (t + 1) ↔ τ - h ∈ Ioc (t - h) (t - h + 1) := by
      simp only [mem_Ioc]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    simp [recovered, McKendrickVonFoerster.charIntegral, Set.indicator, he]

/-- The initial cohort has not disappeared after three time units. -/
example : (∫ τ in Ioi 0, recovered.R 3 τ) = 1 := by
  have hi : Integrable (recovered.R 3) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  rw [noExpiry.recovered_mass (t := 3) (by norm_num) hi.integrableOn]
  have he : Ioi (0 : ℝ) ∩ Ioc 0 1 = Ioc 0 1 := inter_eq_self_of_subset_right Ioc_subset_Ioi_self
  simp [recovered, setIntegral_indicator measurableSet_Ioc, he, Measure.real, Real.volume_Ioc]

/-- For the translated cohort the infected derivative at time `3` is zero. -/
example : HasDerivWithinAt recovered.I 0 (Icc 0 4) 3 := by
  simpa [recovered] using (noExpiry.sir (t := 3) (by norm_num)).2

private def model (a : ℝ) : Model 1 := ⟨1, 1, 0, 1, recoverySusceptibility 0 1 1,
  fun _ => a, 0⟩
private def cohort : Trajectory 1 := ⟨fun _ => 1, 0, 0, fun _ _ _ => 1⟩

-- A vaccine window of length `a` and a constant density one. Dosing offsets the return.
private theorem ageing : IsHostAgeSolution model (fun _ _ _ => 1) 2 (fun _ => cohort) := by
  refine ⟨fun a ha => ⟨zero_le_one, fun _ => ha.le⟩, fun _ _ _ _ _ => zero_le_one,
    fun t _ a _ => ?_, fun t _ a _ => ?_, fun t _ a _ => ?_, fun t _ a _ j => ?_⟩
  · simpa [model, cohort] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · simpa [cohort] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact ⟨by simp [cohort], fun _ _ => by
      simpa [cohort] using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
  · exact ⟨rfl, fun _ _ => by simpa [cohort] using hasDerivAt_const (0 : ℝ) (1 : ℝ)⟩

/-- Mortality is zero, but the expanding vaccine window contributes `+1`, not `0` or `-1`. -/
example : HasDerivAt (fun s => (model (1 + s)).totalPopulation cohort (1 + s)) 1 0 := by
  have h := ageing.population (t := 1) (a := 1) (vR := 0) (v := fun _ => 1)
    (by norm_num) (by norm_num) contDiff_const (fun _ => contDiff_const)
    (hasDerivAt_const _ _) (fun _ => hasDerivAt_id' _)
  simpa [model, cohort] using h

/-- Class zero loses two individuals per unit time, and class one gains exactly two. -/
example : netAgeing ![1, 0] ![2, 3] 0 = -2 ∧ netAgeing ![1, 0] ![2, 3] 1 = 2 := by
  change (0 : ℝ) - 1 * 2 = -2 ∧ (1 : ℝ) * 2 - 0 * 3 = 2
  norm_num

/-- The initial profile supplies returns at the corner, then the delayed inflow takes over. -/
example : windowOutflow 1 0 0 (fun _ => 3) (fun _ => 4) 1 = 3 ∧
    windowOutflow 1 0 0 (fun _ => 3) (fun _ => 4) 2 = 4 := by
  norm_num [windowOutflow]

-- In one class the controller doses at the current susceptible population per unit time.
private def policy : Campaign 1 1 := ⟨fun _ => cohort, fun _ _ _ s _ _ _ => s⟩

private theorem feasible : policy.Feasible (fun _ => model 1) 0 2 (fun _ t => t) := by
  have h : (model 1).IsSolution (fun _ _ => 1) 2 cohort := by
    refine ⟨fun t _ => ?_, fun t _ => ?_, ?_, fun j => ?_⟩
    · exact (hasDerivWithinAt_const t _ _).congr_deriv (by simp [cohort, model])
    · exact (hasDerivWithinAt_const t _ _).congr_deriv (by simp [cohort])
    · constructor <;> intros <;> simp [cohort, McKendrickVonFoerster.charIntegral]
    · constructor <;> intros <;> simp [cohort, McKendrickVonFoerster.charIntegral]
  refine ⟨(isClassSolution_zero (by simp [model]) (by simp [Campaign.rate, policy, cohort])).mpr
    (fun _ => h), fun _ _ _ _ => intervalIntegrable_const, ?_⟩
  intro j t _
  simp [VaccinationPriority.doses, Campaign.rate, policy, cohort]

/-- At time `1/2` the population derivative is zero. Recovery susceptibility is nondecreasing
on the unit window. -/
example : HasDerivAt ((model 1).totalPopulation cohort) 0 (1 / 2) ∧
    MonotoneOn (model 1).ρR (Icc 0 1) := by
  have h := feasible.1.mass_and_returns 0 contDiff_const (fun _ => contDiff_const)
    (continuous_recoverySusceptibility 0 1 1) (fun _ => continuous_const)
    (t := 1 / 2) (by norm_num)
  exact ⟨by simpa [model, policy] using h.1,
    monotoneOn_recoverySusceptibility zero_le_one zero_lt_one⟩

/-- The receiving window ends at `4`, but no one at immune age `2` may come from a source
whose window ended at `1`. The one active unit stays immune, with no return to `S`. -/
example :
    let T : Fin 2 → ℝ := ![1, 4]
    let ν : Fin 2 → ℝ := ![1, 0]
    let x := fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)
    immuneAgeing ν T x 1 2 = 0 ∧ expiryOnEntry ν T x 1 = 0 ∧
      (∫ τ in 0..T 1, immuneAgeing ν T x 1 τ) = 1 := by
  intro T ν x
  have hT : ∀ i, 0 ≤ T i := by intro i; fin_cases i <;> norm_num [T]
  have hb := immuneAgeing_balance ν T x 1 hT (fun _ => intervalIntegrable_const)
  have he : expiryOnEntry ν T x 1 = 0 := by
    change 1 * (∫ _ in min (4 : ℝ) 1..1, (1 : ℝ)) - 0 * (∫ _ in min (4 : ℝ) 4..4, (1 : ℝ)) = 0
    norm_num
  refine ⟨?_, he, ?_⟩
  · rw [immuneAgeing, indicator_of_mem (by norm_num [T] : (2 : ℝ) ∈ Icc 0 (T 1))]
    change 1 * (Icc 0 (T 0)).indicator (x 0) 2 - 0 * (Icc 0 (T 1)).indicator (x 1) 2 = 0
    norm_num [Set.indicator, T]
  · rw [he, add_zero] at hb
    rw [hb]
    change 1 * (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - 0 * (∫ _ in (0 : ℝ)..4, (1 : ℝ)) = 1
    norm_num

/-- In the reverse direction, of four active units one stays immune and three enter `S`. -/
example :
    let T : Fin 2 → ℝ := ![4, 1]
    let ν : Fin 2 → ℝ := ![1, 0]
    let x := fun (_ : Fin 2) (_ : ℝ) => (1 : ℝ)
    expiryOnEntry ν T x 1 = 3 ∧ (∫ τ in 0..T 1, immuneAgeing ν T x 1 τ) = 1 := by
  intro T ν x
  have hT : ∀ i, 0 ≤ T i := by intro i; fin_cases i <;> norm_num [T]
  have hb := immuneAgeing_balance ν T x 1 hT (fun _ => intervalIntegrable_const)
  have he : expiryOnEntry ν T x 1 = 3 := by
    change 1 * (∫ _ in min (1 : ℝ) 4..4, (1 : ℝ)) - 0 * (∫ _ in min (1 : ℝ) 1..1, (1 : ℝ)) = 3
    norm_num
  have hn : netAgeing ν (fun k => ∫ τ in 0..T k, x k τ) 1 = 4 := by
    change 1 * (∫ _ in (0 : ℝ)..4, (1 : ℝ)) - 0 * (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 4
    norm_num
  rw [he, hn] at hb
  exact ⟨he, by linarith⟩

/-- A rule adding the two profile values at age `2` gives rate zero at time `0` for any
trajectory when both windows end at `1`. -/
example (X : Trajectory 1) :
    let P : Campaign 1 1 := ⟨fun _ => X, fun _ _ _ _ V _ R => V 0 2 + R 2⟩
    P.rate (fun _ => model 1) 0 0 0 = 0 := by
  norm_num [Campaign.rate, model, Set.indicator]

end DomainsTest.Biology.Epidemiology.TimeSinceImmunizationSIR.Extensions
