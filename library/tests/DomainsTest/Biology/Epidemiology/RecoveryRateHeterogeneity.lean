/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.RecoveryRateHeterogeneity

/-! # Tests for the SIR and SEIR models with heterogeneous recovery rates

The disease-free states, everyone susceptible, solve both models on every probability space of
traits, for all rates. On a one-point trait space with transmission rate $1$ and no recovery, the
epidemic $S(t) = 1/(1 + e^t)$, $I(t) = e^t/(1 + e^t)$ solves the SIR model with $R(0) = 0$ and
$S(0) = I(0) = 1/2$; its mean recovery time is infinite and it has no herd immunity. On a
one-point trait space a solution is a solution of the Kermack–McKendrick system. The mean recovery
times of the page's recovery-rate profiles are read off the examples theorem.
-/

public section

namespace DomainsTest.Biology.Epidemiology.RecoveryRateHeterogeneity

open Domains.Biology.Epidemiology.RecoveryRateHeterogeneity
open MeasureTheory

/-- Everyone susceptible solves the trait-heterogeneous SIR model, for all rates. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (β : Ω → Ω → ℝ) (γ : Ω → ℝ) :
    IsSIRSolution μ β γ (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) where
  susceptible_nonneg _ _ _ := zero_le_one
  infected_nonneg _ _ _ := le_rfl
  recovered_nonneg _ _ _ := le_rfl
  sum_eq_one _ _ _ := by norm_num
  measurable_susceptible _ _ := measurable_const
  measurable_infected _ _ := measurable_const
  measurable_recovered _ _ := measurable_const
  hasDerivAt_susceptible _ t _ := by simpa using hasDerivAt_const t (1 : ℝ)
  hasDerivAt_infected _ t _ := by simpa using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_recovered _ t _ := by simpa using hasDerivAt_const t (0 : ℝ)

/-- Everyone susceptible solves the trait-heterogeneous SEIR model, for all rates. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (β : Ω → Ω → ℝ) (α γ : Ω → ℝ) :
    IsSEIRSolution μ β α γ (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  susceptible_nonneg _ _ _ := zero_le_one
  exposed_nonneg _ _ _ := le_rfl
  infected_nonneg _ _ _ := le_rfl
  recovered_nonneg _ _ _ := le_rfl
  sum_eq_one _ _ _ := by norm_num
  measurable_susceptible _ _ := measurable_const
  measurable_exposed _ _ := measurable_const
  measurable_infected _ _ := measurable_const
  measurable_recovered _ _ := measurable_const
  hasDerivAt_susceptible _ t _ := by simpa using hasDerivAt_const t (1 : ℝ)
  hasDerivAt_exposed _ t _ := by simpa using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_infected _ t _ := by simpa using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_recovered _ t _ := by simpa using hasDerivAt_const t (0 : ℝ)

/-- The susceptible probability `1 / (1 + eᵗ)` of the SI epidemic on a one-point trait space. -/
noncomputable def siS (t : ℝ) (_ : Unit) : ℝ := (1 + Real.exp t)⁻¹

/-- The infectious probability `eᵗ / (1 + eᵗ)` of the SI epidemic on a one-point trait space. -/
noncomputable def siI (t : ℝ) (_ : Unit) : ℝ := Real.exp t / (1 + Real.exp t)

/-- With transmission rate `1` and no recovery, `siS` and `siI` solve the SIR model. -/
theorem isSIRSolution_si :
    IsSIRSolution (Measure.dirac ()) (fun _ _ => (1 : ℝ)) (fun _ => 0) siS siI (fun _ _ => 0) where
  susceptible_nonneg t _ _ := by unfold siS; positivity
  infected_nonneg t _ _ := by unfold siI; positivity
  recovered_nonneg _ _ _ := le_rfl
  sum_eq_one t _ _ := by
    unfold siS siI
    field_simp
    ring
  measurable_susceptible _ _ := measurable_const
  measurable_infected _ _ := measurable_const
  measurable_recovered _ _ := measurable_const
  hasDerivAt_susceptible _ t _ := by
    have h : HasDerivAt (fun s : ℝ => (1 + Real.exp s)⁻¹) (-Real.exp t / (1 + Real.exp t) ^ 2) t :=
      ((Real.hasDerivAt_exp t).const_add 1).inv (by positivity)
    refine h.congr_deriv ?_
    simp only [integral_dirac, siS, siI]
    field_simp
  hasDerivAt_infected _ t _ := by
    have h : HasDerivAt (fun s : ℝ => Real.exp s / (1 + Real.exp s))
        ((Real.exp t * (1 + Real.exp t) - Real.exp t * Real.exp t) / (1 + Real.exp t) ^ 2) t :=
      (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1) (by positivity)
    refine h.congr_deriv ?_
    simp only [integral_dirac, siS, siI]
    field_simp
    ring
  hasDerivAt_recovered _ t _ := by simpa using hasDerivAt_const t (0 : ℝ)

/-- The SI epidemic has no recovered, and half susceptibles and half infectives, at time `0`. -/
example : ∫ x, (fun _ _ => (0 : ℝ)) 0 x ∂(Measure.dirac ()) = 0 ∧
    ∫ x, siI 0 x ∂(Measure.dirac ()) = 1 / 2 ∧ ∫ x, siS 0 x ∂(Measure.dirac ()) = 1 / 2 := by
  refine ⟨by simp, ?_, ?_⟩ <;> simp [siI, siS] <;> norm_num

/-- With no recovery the mean recovery time is infinite. -/
example : ∫⁻ x, (ENNReal.ofReal ((fun _ => (0 : ℝ)) x))⁻¹ ∂(Measure.dirac ()) = ⊤ := by
  simp

/-- The SI epidemic infects everyone: it does not have the herd immunity property. -/
theorem not_hasHerdImmunity_si : ¬ HasHerdImmunity (Measure.dirac ()) siS := by
  rw [hasHerdImmunity_iff]
  rintro ⟨L, hL, hlim⟩
  have h0 : Filter.Tendsto (fun t => ∫ x, siS t x ∂(Measure.dirac ())) Filter.atTop (nhds 0) := by
    simp only [integral_dirac, siS]
    exact tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop)
  exact hL.ne' (tendsto_nhds_unique hlim h0)

/-- On a one-point trait space, a solution with constant rates is a Kermack–McKendrick solution
of population size `1`, with the Kermack–McKendrick final-size equation. -/
example {S I R : ℝ → Unit → ℝ}
    (h : IsSIRSolution (Measure.dirac ()) (fun _ _ => (1 / 4 : ℝ)) (fun _ => 1 / 6) S I R)
    (hR0 : R 0 () = 0) {Sinf : ℝ} (hS : Filter.Tendsto (fun t => S t ()) Filter.atTop (nhds Sinf))
    (hI : Filter.Tendsto (fun t => I t ()) Filter.atTop (nhds 0)) :
    Sinf = S 0 () * Real.exp (-(1 / 4 / (1 / 6) * (1 - Sinf) / 1)) :=
  h.homogeneous.2 (by norm_num) hR0 Sinf hS hI

/-- The mean recovery time of `γ x = √x / 4` on `[0, 1]` is `8`, and that of the two equally likely
groups with `γ ∈ {0, 1/3}` is infinite. -/
example : ∫⁻ x in Set.Icc (0 : ℝ) 1, (ENNReal.ofReal (Real.sqrt x / 4))⁻¹ = 8 ∧
    ∫⁻ x, (ENNReal.ofReal (if x then (1 / 3 : ℝ) else 0))⁻¹ ∂((1 / 2 : ENNReal) •
      (Measure.dirac false + Measure.dirac true)) = ⊤ :=
  ⟨recoveryRate_examples.2.2.2.2, recoveryRate_examples.2.1.2⟩

end DomainsTest.Biology.Epidemiology.RecoveryRateHeterogeneity
