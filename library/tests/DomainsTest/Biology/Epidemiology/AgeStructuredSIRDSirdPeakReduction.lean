/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdPeakReduction
import Domains.Biology.Epidemiology.SIRExistence
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Tests for peak reduction in the one-class SIRD model

* A town of forty people with an explicit vaccinated trajectory and an existing unvaccinated
  one: every hypothesis holds, and at some `s ≥ 0` the unvaccinated count exceeds the vaccinated
  count at `log 2 / 2`.
* A vaccination pulse on `[0, 1]`: the rate is discontinuous and zero afterwards.
* Any model from a common admissible start with initial infection, initial growth, and rate-1
  vaccination: some unvaccinated time exceeds all vaccinated times.
-/

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdPeakReduction

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
open MeasureTheory Set

noncomputable section

/-- Forty people, transmission coefficient `λ M / N = 1 / 10` and removal rate one, split into
recovery and death. Half of the vaccinations are effective. -/
private def town : Parameters 1 where
  classes := Nat.one_pos
  size _ := 40
  contact _ _ := 8
  transmission := 1 / 2
  recovery _ := 3 / 4
  mortality _ := 1 / 4
  efficacy _ := 1 / 2
  size_pos _ := by norm_num
  contact_nonneg _ _ := by norm_num
  transmission_mem := by norm_num
  recovery_nonneg _ := by norm_num
  mortality_nonneg _ := by norm_num
  removal_pos _ := by norm_num
  efficacy_mem _ := by norm_num

/-- Twenty susceptibles, one infected and nineteen recovered. -/
private def start : State 1 := ((fun _ => 20, fun _ => 1), (fun _ => 19, fun _ => 0))

private lemma start_mem : start ∈ town.box := by
  intro k
  norm_num [start, town]

private lemma town_growth :
    town.size 0 * town.removal 0 < town.transmission * town.contact 0 0 * start.1.1 0 := by
  norm_num [Parameters.removal, start, town]

private lemma town_field (y : State 1) (u : Fin 1 → ℝ) : town.field y u =
    ((fun _ => -(y.1.1 0 * y.1.2 0 / 10) - u 0 / 2 * y.1.1 0,
      fun _ => y.1.1 0 * y.1.2 0 / 10 - y.1.2 0),
      (fun _ => 3 / 4 * y.1.2 0 + u 0 / 2 * y.1.1 0, fun _ => y.1.2 0 / 4)) := by
  have hforce : town.force y.1.2 0 = y.1.2 0 / 10 := by
    rw [Parameters.force, Finset.univ_unique, Finset.sum_singleton]
    change 1 / 2 * (8 * y.1.2 0 / 40) = y.1.2 0 / 10
    ring
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext k <;>
    obtain rfl := Subsingleton.elim k 0
  · change -(y.1.1 0 * town.force y.1.2 0) - 1 / 2 * u 0 * y.1.1 0 = _
    rw [hforce]
    ring
  · change y.1.1 0 * town.force y.1.2 0 - (3 / 4 + 1 / 4) * y.1.2 0 = _
    rw [hforce]
    ring
  · change 3 / 4 * y.1.2 0 + 1 / 2 * u 0 * y.1.1 0 = _
    ring
  · change 1 / 4 * y.1.2 0 = _
    ring

/-- Classical solutions are solutions in integral form. -/
private lemma isSolutionOn_of_hasDerivAt {u : ℝ → Fin 1 → ℝ} {x : ℝ → State 1}
    (hd : ∀ t, 0 ≤ t → HasDerivAt x (town.field (x t) (u t)) t)
    (hc : ContinuousOn (fun t => town.field (x t) (u t)) (Ici 0)) :
    town.IsSolutionOn u x (Ici 0) := by
  intro t ht
  have hsub : uIcc 0 t ⊆ Ici 0 := by
    rw [uIcc_of_le ht]
    exact Icc_subset_Ici_self
  have hint := (hc.mono hsub).intervalIntegrable (μ := volume)
  exact ⟨hint, by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (hsub hs)) hint]
    exact (add_sub_cancel _ _).symm⟩

/-- The infected count of the vaccinated trajectory. -/
private def infected (t : ℝ) : ℝ := Real.exp (1 - Real.exp (-2 * t) - t)

/-- The vaccination rate that makes the susceptible count decay like `exp (-2 t)`. -/
private def rate (t : ℝ) (_ : Fin 1) : ℝ := 4 - infected t / 5

private lemma continuous_infected : Continuous infected := by
  unfold infected
  fun_prop

private lemma continuous_rate : Continuous rate := by
  unfold rate
  exact continuous_pi fun _ => continuous_const.sub (continuous_infected.div_const 5)

private lemma rate_pos {t : ℝ} (ht : 0 ≤ t) : 0 < rate t 0 := by
  have h : infected t ≤ Real.exp 1 :=
    Real.exp_le_exp.2 (by linarith [Real.exp_pos (-2 * t)])
  rw [rate]
  linarith [Real.exp_one_lt_three]

private lemma hasDerivAt_infected (t : ℝ) :
    HasDerivAt infected (infected t * (2 * Real.exp (-2 * t) - 1)) t := by
  have h := (((((hasDerivAt_id t).const_mul (-2)).exp).const_sub 1).sub (hasDerivAt_id t)).exp
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, infected, id]
  ring

/-- An explicit trajectory from `start` under the vaccination rate `rate`. -/
private def vaccinated (t : ℝ) : State 1 :=
  ((fun _ => 20 * Real.exp (-2 * t), fun _ => infected t),
    (fun _ => 19 + ∫ s in (0 : ℝ)..t,
      (3 / 4 * infected s + rate s 0 / 2 * (20 * Real.exp (-2 * s))),
      fun _ => ∫ s in (0 : ℝ)..t, infected s / 4))

private lemma vaccinated_zero : vaccinated 0 = start := by
  simp [vaccinated, start, infected]

private lemma isSolutionOn_vaccinated : town.IsSolutionOn rate vaccinated (Ici 0) := by
  have hrate : Continuous fun s => rate s 0 := (continuous_apply 0).comp continuous_rate
  have hI := continuous_infected
  refine isSolutionOn_of_hasDerivAt (fun t _ => ?_) (Continuous.continuousOn ?_)
  · rw [town_field]
    refine ((hasDerivAt_pi.2 fun _ => ?_).prodMk (hasDerivAt_pi.2 fun _ => ?_)).prodMk
      ((hasDerivAt_pi.2 fun _ => ?_).prodMk (hasDerivAt_pi.2 fun _ => ?_))
    · refine (((hasDerivAt_id t).const_mul (-2)).exp.const_mul 20).congr_deriv ?_
      simp only [vaccinated, rate, id]
      ring
    · refine (hasDerivAt_infected t).congr_deriv ?_
      simp only [vaccinated]
      ring
    · exact ((Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt).const_add 19
    · exact (Continuous.integral_hasStrictDerivAt (by fun_prop) 0 t).hasDerivAt
  · simp only [town_field, vaccinated]
    fun_prop

private lemma exists_unvaccinated :
    ∃ y : ℝ → State 1, y 0 = start ∧ town.IsSolutionOn 0 y (Ici 0) := by
  obtain ⟨S, I, R, h, hS, hI, hR, -⟩ :=
    MathlibExt.Biology.Epidemiology.SIR.exists_isSolution_nonneg (β := 4) (γ := 1) (N := 40)
      zero_le_one (S₀ := 20) (I₀ := 1) (R₀ := 0) (by norm_num) zero_le_one le_rfl
  have hSc : ContinuousOn S (Ici 0) := fun t ht =>
    (h.hasDerivAt_susceptible t ht).continuousAt.continuousWithinAt
  have hIc : ContinuousOn I (Ici 0) := fun t ht =>
    (h.hasDerivAt_infected t ht).continuousAt.continuousWithinAt
  refine ⟨fun t => ((fun _ => S t, fun _ => I t),
      (fun _ => 19 + 3 / 4 * R t, fun _ => 1 / 4 * R t)),
    by simp [start, hS, hI, hR], isSolutionOn_of_hasDerivAt (fun t ht => ?_) ?_⟩
  · rw [town_field]
    refine ((hasDerivAt_pi.2 fun _ => ?_).prodMk (hasDerivAt_pi.2 fun _ => ?_)).prodMk
      ((hasDerivAt_pi.2 fun _ => ?_).prodMk (hasDerivAt_pi.2 fun _ => ?_))
    · refine (h.hasDerivAt_susceptible t ht).congr_deriv ?_
      simp only [Pi.zero_apply]
      ring
    · refine (h.hasDerivAt_infected t ht).congr_deriv ?_
      ring
    · refine (((h.hasDerivAt_removed t ht).const_mul (3 / 4)).const_add 19).congr_deriv ?_
      simp only [Pi.zero_apply]
      ring
    · refine ((h.hasDerivAt_removed t ht).const_mul (1 / 4)).congr_deriv ?_
      ring
  · simp only [town_field, Pi.zero_apply]
    fun_prop

-- The hypotheses hold together for two trajectories of the town, so the conclusion does too.
example : ∃ x y : ℝ → State 1, x 0 = start ∧ y 0 = start ∧
    town.IsSolutionOn rate x (Ici 0) ∧ town.IsSolutionOn 0 y (Ici 0) ∧
    ∃ a b : ℝ, IsGreatest ((fun t => (x t).1.2 0) '' Ici 0) a ∧
      IsGreatest ((fun t => (y t).1.2 0) '' Ici 0) b ∧ a < b := by
  obtain ⟨y, hy₀, hy⟩ := exists_unvaccinated
  refine ⟨vaccinated, y, vaccinated_zero, hy₀, isSolutionOn_vaccinated, hy, ?_⟩
  exact sird_peak_reduction town rate (fun t ht => (rate_pos ht).le)
    (fun T _ => continuous_rate.intervalIntegrable 0 T) ⟨1, one_pos, fun t ht => rate_pos ht.1⟩
    vaccinated y (vaccinated_zero ▸ start_mem) (hy₀.trans vaccinated_zero.symm)
    (vaccinated_zero ▸ le_rfl) (vaccinated_zero ▸ town_growth) isSolutionOn_vaccinated hy

-- Every unvaccinated epidemic from the same start exceeds at some `s ≥ 0` the vaccinated value at
-- `log 2 / 2`.
example (y : ℝ → State 1) (hy₀ : y 0 = start) (hy : town.IsSolutionOn 0 y (Ici 0)) :
    ∃ s ≥ 0, Real.exp ((1 - Real.log 2) / 2) < (y s).1.2 0 := by
  obtain ⟨a, b, ha, ⟨⟨s, hs, rfl⟩, -⟩, hab⟩ := sird_peak_reduction town rate
    (fun t ht => (rate_pos ht).le) (fun T _ => continuous_rate.intervalIntegrable 0 T)
    ⟨1, one_pos, fun t ht => rate_pos ht.1⟩ vaccinated y (vaccinated_zero ▸ start_mem)
    (hy₀.trans vaccinated_zero.symm) (vaccinated_zero ▸ le_rfl) (vaccinated_zero ▸ town_growth)
    isSolutionOn_vaccinated hy
  refine ⟨s, hs, lt_of_le_of_lt ?_ hab⟩
  have hlog : (0 : ℝ) ≤ Real.log 2 / 2 := by positivity
  refine le_of_eq_of_le ?_ (ha.2 ⟨Real.log 2 / 2, hlog, rfl⟩)
  have hexp : Real.exp (-2 * (Real.log 2 / 2)) = 1 / 2 := by
    rw [show -2 * (Real.log 2 / 2) = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log two_pos, one_div]
  simp only [vaccinated, infected, hexp]
  congr 1
  ring

/-- Vaccination at rate one up to time one, and none afterwards. -/
private def pulse (t : ℝ) (_ : Fin 1) : ℝ := if t ≤ 1 then 1 else 0

-- A discontinuous rate that stops: a campaign on `[0, 1]` already lowers the peak.
example (x y : ℝ → State 1) (hx₀ : x 0 = start) (hy₀ : y 0 = start)
    (hx : town.IsSolutionOn pulse x (Ici 0)) (hy : town.IsSolutionOn 0 y (Ici 0)) :
    ∃ a b : ℝ, IsGreatest ((fun t => (x t).1.2 0) '' Ici 0) a ∧
      IsGreatest ((fun t => (y t).1.2 0) '' Ici 0) b ∧ a < b := by
  have hanti : AntitoneOn (fun t : ℝ => if t ≤ 1 then (1 : ℝ) else 0) univ := by
    intro s _ t _ hst
    dsimp only
    split_ifs <;> linarith
  have hint (T : ℝ) : IntervalIntegrable pulse volume 0 T := by
    have h := (hanti.mono (subset_univ (uIcc 0 T))).intervalIntegrable (μ := volume)
    exact ⟨integrable_pi_iff.2 fun _ => h.1, integrable_pi_iff.2 fun _ => h.2⟩
  refine sird_peak_reduction town pulse (fun t _ => ?_) (fun T _ => hint T)
    ⟨1, one_pos, fun t ht => ?_⟩ x y (hx₀ ▸ start_mem) (hy₀.trans hx₀.symm) (hx₀ ▸ le_rfl)
    (hx₀ ▸ town_growth) hx hy
  · unfold pulse
    split_ifs <;> norm_num
  · rw [pulse, ite_eq_left ht.2]
    exact one_pos

-- In any one-class model, one time of the unvaccinated epidemic is worse than every time of
-- the epidemic with vaccination at rate one.
example (p : Parameters 1) (x y : ℝ → State 1) (h₀ : x 0 ∈ p.box) (heq : y 0 = x 0)
    (hi : 1 ≤ (x 0).1.2 0)
    (hs : p.size 0 * p.removal 0 < p.transmission * p.contact 0 0 * (x 0).1.1 0)
    (hx : p.IsSolutionOn (fun _ _ => 1) x (Ici 0)) (hy : p.IsSolutionOn 0 y (Ici 0)) :
    ∃ s ≥ 0, ∀ t ≥ 0, (x t).1.2 0 < (y s).1.2 0 := by
  obtain ⟨a, b, ha, ⟨⟨s, hs', rfl⟩, -⟩, hab⟩ := sird_peak_reduction p (fun _ _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => intervalIntegrable_const)
    ⟨1, one_pos, fun _ _ => one_pos⟩ x y h₀ heq hi hs hx hy
  exact ⟨s, hs', fun t ht => (ha.2 ⟨t, ht, rfl⟩).trans_lt hab⟩

end

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdPeakReduction
