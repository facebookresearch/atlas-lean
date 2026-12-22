/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.DistributedRecoverySIRD
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Tests for the SIRD model with time-distributed recovery and death rates

Non-vacuity witnesses for `IsSolution`:

* for every `|c| ≤ 1`, an explicit solution with `N = 2`, `I₀ = 1`, the recovery rate
  `r(s) = e^{-s}` (so that `∫₀^∞ r = 1`), no deaths, and the incidence `J(t) = c e^{-2t}`:
  `S(t) = 1 - c (1 - e^{-2t}) / 2`, `I(t) = 1 + c (e^{-t} - e^{-2t})`,
  `R(t) = c (1 - e^{-t})² / 2`, `D = 0`, with the transmission rate `β = N J / (S I)`. For `c = 1`
  it meets the hypotheses of the positivity theorem and of the inversion formula; for `c = -1`
  the transmission rate is negative at every time `t ≥ 0` and `R(1) < 0`, so the hypothesis
  `β ≥ 0` of the positivity theorem cannot be dropped;
* the solution without transmission (`β = 0`), the constant state `S = I = 1`, `R = D = 0`, in
  which the initial case stays infected, for the step kernels `r = d = 1/4` on `[0, 2)`, under
  which every cohort of new infections leaves the infected compartment by the disease duration
  `2` (`(r₀ + d₀) τ = 1`); the reduction for a fixed disease duration applies to it, with `J = 0`.
-/

namespace DomainsTest.Biology.Epidemiology.DistributedRecoverySIRD

open MeasureTheory Set Real
open Domains.Biology.Epidemiology.DistributedRecoverySIRD

/-- `u(t) = e^{-t}`. -/
noncomputable def u (t : ℝ) : ℝ := exp (-t)

/-- Susceptibles of the explicit solution: `S(t) = 1 - c (1 - e^{-2t}) / 2`. -/
noncomputable def susc (c t : ℝ) : ℝ := 1 - c * (1 - u t ^ 2) / 2

/-- Infected individuals of the explicit solution: `I(t) = 1 + c (e^{-t} - e^{-2t})`. -/
noncomputable def infd (c t : ℝ) : ℝ := 1 + c * (u t - u t ^ 2)

/-- Recovered individuals of the explicit solution: `R(t) = c (1 - e^{-t})² / 2`. -/
noncomputable def recd (c t : ℝ) : ℝ := c * (1 - u t) ^ 2 / 2

/-- Transmission rate of the explicit solution: `β = N J / (S I)` with `N = 2` and
`J(t) = c e^{-2t}`. -/
noncomputable def rate (c t : ℝ) : ℝ := 2 * (c * u t ^ 2) / (susc c t * infd c t)

lemma u_pos (t : ℝ) : 0 < u t := exp_pos _

lemma u_le_one {t : ℝ} (ht : 0 ≤ t) : u t ≤ 1 := exp_le_one_iff.2 (by linarith)

lemma u_zero : u 0 = 1 := by simp [u]

lemma hasDerivAt_u (t : ℝ) : HasDerivAt u (-u t) t := by
  have h := (hasDerivAt_neg t).exp
  simp only [mul_neg, mul_one] at h
  exact h

lemma susc_pos {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 ≤ t) : 0 < susc c t := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  have hu := u_pos t
  have hu₁ := u_le_one ht
  have hsq : u t ^ 2 ≤ 1 := by nlinarith
  unfold susc
  nlinarith [mul_le_mul_of_nonneg_right hc₂ (sub_nonneg.2 hsq), sq_nonneg (u t)]

lemma infd_pos {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 ≤ t) : 0 < infd c t := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  have hu := u_pos t
  have hu₁ := u_le_one ht
  have h0 : 0 ≤ u t - u t ^ 2 := by nlinarith
  have h4 : u t - u t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (u t - 1 / 2)]
  unfold infd
  nlinarith [mul_le_mul_of_nonneg_right hc₁ h0]

lemma incidence_eq {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 ≤ t) :
    rate c t * susc c t * infd c t / 2 = c * u t ^ 2 := by
  have hS := (susc_pos hc ht).ne'
  have hI := (infd_pos hc ht).ne'
  unfold rate
  field_simp

lemma continuousOn_rate {c : ℝ} (hc : |c| ≤ 1) : ContinuousOn (rate c) (Ici 0) := by
  have hu : Continuous u := continuous_exp.comp continuous_neg
  refine ContinuousOn.div (by fun_prop) (by unfold susc infd; fun_prop) fun t ht => ?_
  exact (mul_pos (susc_pos hc ht) (infd_pos hc ht)).ne'

lemma rate_nonneg {c t : ℝ} (hc₀ : 0 ≤ c) (hc : |c| ≤ 1) (ht : 0 ≤ t) : 0 ≤ rate c t := by
  unfold rate
  exact div_nonneg (by have := u_pos t; positivity)
    (mul_pos (susc_pos hc ht) (infd_pos hc ht)).le

-- The outflow `∫₀ᵗ e^{-(t - η)} J(η) dη = c (e^{-t} - e^{-2t})`.
lemma outflow_eq {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 ≤ t) :
    ∫ η in 0..t, exp (-(t - η)) * (rate c η * susc c η * infd c η / 2) =
      c * (u t - u t ^ 2) := by
  have hcongr : ∫ η in 0..t, exp (-(t - η)) * (rate c η * susc c η * infd c η / 2) =
      ∫ η in 0..t, c * exp (-t) * exp (-η) := by
    refine intervalIntegral.integral_congr fun η hη => ?_
    rw [uIcc_of_le ht] at hη
    have he : exp (-(t - η)) * exp (-η) ^ 2 = exp (-t) * exp (-η) := by
      rw [sq]
      simp only [← Real.exp_add]
      congr 1
      ring
    rw [incidence_eq hc hη.1, u]
    calc exp (-(t - η)) * (c * exp (-η) ^ 2) = c * (exp (-(t - η)) * exp (-η) ^ 2) := by ring
      _ = c * exp (-t) * exp (-η) := by rw [he]; ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (f := fun x => exp x), integral_exp, neg_zero, exp_zero]
  unfold u
  ring

lemma hasDerivAt_susc (c t : ℝ) : HasDerivAt (susc c) (-(c * u t ^ 2)) t := by
  have h := ((((hasDerivAt_u t).pow 2).const_sub 1).const_mul c).div_const 2 |>.const_sub 1
  unfold susc
  convert h using 1
  rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

lemma hasDerivAt_infd (c t : ℝ) : HasDerivAt (infd c) (c * (2 * u t ^ 2 - u t)) t := by
  have h := (((hasDerivAt_u t).sub ((hasDerivAt_u t).pow 2)).const_mul c).const_add 1
  unfold infd
  convert h using 1
  rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

lemma hasDerivAt_recd (c t : ℝ) : HasDerivAt (recd c) (c * (u t - u t ^ 2)) t := by
  have h := ((((hasDerivAt_u t).const_sub 1).pow 2).const_mul c).div_const 2
  unfold recd
  convert h using 1
  rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  ring

/-- For every `|c| ≤ 1`, the explicit solution with recovery rate `e^{-s}`, no deaths and
incidence `c e^{-2t}` solves the model: a non-vacuity witness for `IsSolution` with a nonzero
kernel and a nonzero incidence. -/
theorem isSolution_explicit {c : ℝ} (hc : |c| ≤ 1) :
    IsSolution 2 1 (rate c) (fun s => exp (-s)) (fun _ => 0) (susc c) (infd c) (recd c)
      (fun _ => 0) where
  population_pos := by norm_num
  initial_pos := by norm_num
  recovery_nonneg := fun s _ => (exp_pos _).le
  death_nonneg := fun _ _ => le_rfl
  integrableOn_recovery := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  integrableOn_death := integrableOn_zero
  integral_le_one := by
    simp only [add_zero]
    rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]
  hasDerivAt_susceptible := fun t ht => by
    rw [incidence_eq hc ht.le]
    exact hasDerivAt_susc c t
  hasDerivAt_infected := fun t ht => by
    simp only [add_zero]
    rw [outflow_eq hc ht.le, incidence_eq hc ht.le]
    convert hasDerivAt_infd c t using 1
    ring
  hasDerivAt_recovered := fun t ht => by
    rw [outflow_eq hc ht.le]
    exact hasDerivAt_recd c t
  hasDerivAt_dead := fun t _ => by
    simpa using hasDerivAt_const t (0 : ℝ)
  continuousWithinAt_susceptible := (hasDerivAt_susc c 0).continuousAt.continuousWithinAt
  continuousWithinAt_infected := (hasDerivAt_infd c 0).continuousAt.continuousWithinAt
  continuousWithinAt_recovered := (hasDerivAt_recd c 0).continuousAt.continuousWithinAt
  continuousWithinAt_dead := continuousWithinAt_const
  susceptible_zero := by simp [susc, u_zero]; norm_num
  infected_zero := by simp [infd, u_zero]
  recovered_zero := by simp [recd, u_zero]
  dead_zero := rfl

/-- For `c = 1` the transmission rate is nonnegative and continuous and `I₀ = 1 ≤ N = 2`, so
`IsSolution.positivity` applies: `S, R, D ≥ 0` and `I > 0` at every time `t ≥ 0`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ susc 1 t ∧ 0 < infd 1 t ∧ 0 ≤ recd 1 t ∧ (0 : ℝ) ≤ 0 :=
  (isSolution_explicit (by norm_num)).positivity (continuousOn_rate (by norm_num))
    (fun _ ht => rate_nonneg zero_le_one (by norm_num) ht) (by norm_num) ht

/-- For `c = 1` and `I₀ = 1 < N = 2`, the transmission rate is read off the incidence, the
prevalence and the cumulative incidence at every time `t ≥ 0`
(`IsSolution.transmissionRate_eq_of_lt`). -/
example {t : ℝ} (ht : 0 ≤ t) :
    rate 1 t = 2 * (rate 1 t * susc 1 t * infd 1 t / 2) /
      (infd 1 t * (susc 1 0 - ∫ η in 0..t, rate 1 η * susc 1 η * infd 1 η / 2)) :=
  (isSolution_explicit (by norm_num)).transmissionRate_eq_of_lt (continuousOn_rate (by norm_num))
    (fun _ ht => rate_nonneg zero_le_one (by norm_num) ht) (by norm_num) ht

/-- The population of the explicit solution stays `N = 2` (`IsSolution.total_eq`). -/
example {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 ≤ t) :
    susc c t + infd c t + recd c t + 0 = 2 :=
  (isSolution_explicit hc).total_eq (continuousOn_rate hc) ht

/-- **The hypothesis `β ≥ 0` cannot be dropped from `IsSolution.positivity`.** For `c = -1`, the
explicit solution has a transmission rate continuous on `[0, ∞)`, and `I₀ = 1 ≤ N = 2`, but the
transmission rate is negative at every time `t ≥ 0`, and `R(1) < 0`. -/
example : IsSolution 2 1 (rate (-1)) (fun s => exp (-s)) (fun _ => 0) (susc (-1)) (infd (-1))
    (recd (-1)) (fun _ => 0) ∧ ContinuousOn (rate (-1)) (Ici 0) ∧
      (∀ t, 0 ≤ t → rate (-1) t < 0) ∧ recd (-1) 1 < 0 := by
  have hc : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hu : u 1 < 1 := exp_lt_one_iff.2 (by norm_num)
  refine ⟨isSolution_explicit hc, continuousOn_rate hc, fun t ht => ?_, ?_⟩
  · unfold rate
    have := u_pos t
    exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos (susc_pos hc ht) (infd_pos hc ht))
  · unfold recd
    have : 0 < (1 - u 1) ^ 2 := by
      have : 0 < 1 - u 1 := by linarith
      positivity
    linarith

/-- The step kernel equal to `c` on `(-∞, 2)` and to `0` on `[2, ∞)`. -/
noncomputable def step (c s : ℝ) : ℝ := if s < 2 then c else 0

lemma step_eq_indicator (c : ℝ) : step c = (Iio 2).indicator fun _ => c := by
  funext s
  simp [step, indicator, mem_Iio]

/-- Without transmission (`β = 0`), the constant state `S = I = 1`, `R = D = 0`, in which the
initial case stays infected, solves the model for the step kernels `r = d = 1/4` on `[0, 2)`, under
which every cohort of new infections leaves the infected compartment by the disease duration `2`:
a non-vacuity witness for the kernel hypotheses with `∫₀^∞ (r + d) = 1`. -/
theorem isSolution_step :
    IsSolution 2 1 (fun _ => 0) (step (1 / 4)) (step (1 / 4)) (fun _ => 1) (fun _ => 1)
      (fun _ => 0) (fun _ => 0) where
  population_pos := by norm_num
  initial_pos := by norm_num
  recovery_nonneg := fun s _ => by unfold step; split_ifs <;> norm_num
  death_nonneg := fun s _ => by unfold step; split_ifs <;> norm_num
  integrableOn_recovery := by
    rw [step_eq_indicator, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ici]
    exact integrableOn_const (by simp)
  integrableOn_death := by
    rw [step_eq_indicator, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ici]
    exact integrableOn_const (by simp)
  integral_le_one := by
    have hsum : (fun s => step (1 / 4) s + step (1 / 4) s) =
        (Iio 2).indicator fun _ => (1 / 2 : ℝ) := by
      funext s
      simp only [step, indicator, mem_Iio]
      split_ifs <;> norm_num
    rw [hsum, setIntegral_indicator measurableSet_Iio, Ici_inter_Iio, setIntegral_const,
      Measure.real, Real.volume_Ico]
    norm_num
  hasDerivAt_susceptible := fun t _ => by
    simpa using hasDerivAt_const t (1 : ℝ)
  hasDerivAt_infected := fun t _ => by
    simpa using hasDerivAt_const t (1 : ℝ)
  hasDerivAt_recovered := fun t _ => by
    simpa using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_dead := fun t _ => by
    simpa using hasDerivAt_const t (0 : ℝ)
  continuousWithinAt_susceptible := continuousWithinAt_const
  continuousWithinAt_infected := continuousWithinAt_const
  continuousWithinAt_recovered := continuousWithinAt_const
  continuousWithinAt_dead := continuousWithinAt_const
  susceptible_zero := by norm_num
  infected_zero := rfl
  recovered_zero := rfl
  dead_zero := rfl

/-- The reduction for a fixed disease duration applies to the step kernels: for `t ≥ 2`, the
recoveries read `R'(t) = (1/4) ∫_{t-2}^t J` (`IsSolution.hasDerivAt_of_stepKernel`), here with
`J = 0`. -/
example {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (1 / 4 * ∫ _ in (t - 2)..t, (0 : ℝ) * 1 * 1 / 2) t :=
  (isSolution_step.hasDerivAt_of_stepKernel (r₀ := 1 / 4) (d₀ := 1 / 4) (by norm_num)
    (fun _ _ hs => ite_eq_left hs) (fun _ hs => ite_eq_right (not_lt.2 hs))
    (fun _ _ hs => ite_eq_left hs) (fun _ hs => ite_eq_right (not_lt.2 hs)) ht).2.1

end DomainsTest.Biology.Epidemiology.DistributedRecoverySIRD
