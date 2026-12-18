/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.InducedResistanceDosingExistsIsExtremalLiftOfIsTimeOptimal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests: maximum principle before the critical line

A concrete normal extremal lift for a logistic trajectory under the maximal dose shows that the
conclusion is satisfiable with a nonvanishing switching function, and two corollaries of
`exists_isExtremalLift_of_isTimeOptimal` give sign implications for the optimal dose where the
switching function is nonzero and show nondegeneracy of an abnormal lift before the critical line.
-/

open MeasureTheory Set Domains.Biology.CancerGenomics.InducedResistanceDosing
open WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted

namespace DomainsTest.Biology.CancerGenomics.InducedResistanceDosingExistsIsExtremalLiftOfIsTimeOptimal

@[expose] public section

/-- Parameters for a logistic trajectory with positive maximal dose and no conversion. -/
noncomputable def logisticParams : Params where
  ε := 0
  α := 0
  d := 1
  pr := 0
  M := 1 / 4
  Vc := 1 / 2
  ε_nonneg := le_rfl
  α_nonneg := le_rfl
  d_pos := one_pos
  pr_nonneg := le_rfl
  pr_lt_one := zero_lt_one
  M_pos := by norm_num
  Vc_pos := by norm_num
  Vc_lt := by norm_num

private noncomputable def population (t : ℝ) : ℝ :=
  (3 / 4) / (1 + Real.exp (-(3 / 4) * t))

private theorem population_pos (t : ℝ) : 0 < population t := by
  unfold population
  positivity

private theorem population_lt (t : ℝ) : population t < 3 / 4 := by
  have he := Real.exp_pos (-(3 / 4 : ℝ) * t)
  rw [population, div_lt_iff₀ (by positivity)]
  nlinarith

private theorem hasDerivAt_population (t : ℝ) :
    HasDerivAt population ((3 / 4 - population t) * population t) t := by
  have h := (hasDerivAt_id t).const_mul (-(3 / 4 : ℝ))
  have h' := (hasDerivAt_const t (1 : ℝ)).add h.exp
  have hp : 0 < 1 + Real.exp (-(3 / 4 : ℝ) * t) := by positivity
  refine ((hasDerivAt_const t (3 / 4 : ℝ)).div h' hp.ne').congr_deriv ?_
  dsimp [population]
  field_simp [hp.ne']
  ring

private theorem continuous_population : Continuous population :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_population t).continuousAt

private noncomputable def state (t : ℝ) : ℝ × ℝ := (population t, 0)

private theorem isTrajectory_state : IsTrajectory logisticParams (fun _ => 1 / 4) state := by
  refine ⟨(continuous_population.prodMk continuous_const).continuousOn, ?_, ?_⟩
  · intro t _
    have hcont : Continuous (fun s => (3 / 4 - population s) * population s) := by
      have := continuous_population
      fun_prop
    have heq : (∫ s in (0 : ℝ)..t,
        ((drift logisticParams (state s)).1 + (1 / 4) * (doseField logisticParams (state s)).1)) =
        ∫ s in (0 : ℝ)..t, (3 / 4 - population s) * population s := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [state, drift, doseField, logisticParams]
      ring
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_population s)
      (hcont.intervalIntegrable _ _)]
    simp [state]
  · intro t _
    simp [state, drift, doseField, logisticParams]

private noncomputable def covector₁ (t : ℝ) : ℝ :=
  ((3 / 4 - population t) * population t)⁻¹

private theorem hasDerivAt_covector₁ (t : ℝ) :
    HasDerivAt covector₁ ((2 * population t - 3 / 4) * covector₁ t) t := by
  have h := hasDerivAt_population t
  have h' := ((hasDerivAt_const t (3 / 4 : ℝ)).sub h).mul h
  have hpos := mul_pos (sub_pos.mpr (population_lt t)) (population_pos t)
  let A := (3 / 4 - population t) * population t
  have hA : A ≠ 0 := hpos.ne'
  have h'' : HasDerivAt (fun s => (3 / 4 - population s) * population s)
      ((3 / 4 - 2 * population t) * A) t := by
    refine h'.congr_deriv ?_
    dsimp [A]
    ring
  refine (h''.inv hA).congr_deriv ?_
  change -((3 / 4 - 2 * population t) * A) / A ^ 2 = (2 * population t - 3 / 4) * A⁻¹
  field_simp [hA]
  ring

private theorem continuous_covector₁ : Continuous covector₁ :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_covector₁ t).continuousAt

private noncomputable def covector (t : ℝ) : ℝ × ℝ :=
  (covector₁ t, ∫ s in (0 : ℝ)..t, population s * covector₁ s)

-- The maximal dose has a normal lift with a strictly negative switching function.
example :
    IsTrajectory logisticParams (fun _ => 1 / 4) state ∧
    IsExtremalLift logisticParams (fun _ => 1 / 4) state (1 / 4) 1 covector ∧
    ∀ t, switchingFunction logisticParams (covector t) (state t) < 0 := by
  have hF : Continuous (fun t => population t * covector₁ t) :=
    continuous_population.mul continuous_covector₁
  have hsw (t : ℝ) : switchingFunction logisticParams (covector t) (state t) < 0 := by
    have h₁ := population_pos t
    have h₂ := sub_pos.mpr (population_lt t)
    have h₃ : 0 < covector₁ t := inv_pos.mpr (mul_pos h₂ h₁)
    simp only [switchingFunction, doseField, logisticParams, state, covector]
    linarith [mul_pos h₃ h₁]
  refine ⟨isTrajectory_state, ⟨zero_le_one, ?_, ?_, ?_, fun _ _ => Or.inl one_ne_zero, ?_, ?_⟩,
    hsw⟩
  · exact (continuous_covector₁.prodMk
      (intervalIntegral.continuous_primitive hF.intervalIntegrable 0)).continuousOn
  · intro t _
    have hcont : Continuous (fun s => (2 * population s - 3 / 4) * covector₁ s) := by
      have := continuous_population
      have := continuous_covector₁
      fun_prop
    have heq : (∫ s in (0 : ℝ)..t, (adjointRate logisticParams (state s) (1 / 4) (covector s)).1) =
        ∫ s in (0 : ℝ)..t, (2 * population s - 3 / 4) * covector₁ s := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [adjointRate, logisticParams, state, covector]
      ring
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_covector₁ s)
      (hcont.intervalIntegrable _ _)]
    simp [covector]
  · intro t _
    simp [adjointRate, logisticParams, state, covector]
  · apply ae_of_all
    intro t v hv
    unfold hamiltonian
    exact add_le_add_right (mul_le_mul_of_nonpos_right hv.2 (hsw t).le) _
  · apply ae_of_all
    intro t
    have hpos := mul_pos (sub_pos.mpr (population_lt t)) (population_pos t)
    have hid := inv_mul_cancel₀ hpos.ne'
    simp only [hamiltonian, switchingFunction, drift, doseField, logisticParams, state, covector]
    unfold covector₁
    linear_combination hid

-- Before the critical line, the sign implications hold almost everywhere where the switching
-- function is nonzero. They impose no condition at its zeros.
example (P : Params) {x₀ : ℝ × ℝ} {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T t₁ δ : ℝ}
    (hopt : IsTimeOptimal P x₀ u x T) (hx₀ : x₀ ∈ preFailureRegion P) (hx₀₁ : 0 < x₀.1)
    (ht₁ : 0 < t₁) (hN : tumourVolume (x t₁) = P.Vc)
    (hbefore : ∀ t ∈ Ico 0 t₁, tumourVolume (x t) < P.Vc) (hδ : 0 < δ) (hδt : δ < t₁) :
    ∃ p : ℝ → ℝ × ℝ, ∀ᵐ t ∂(volume.restrict (Icc 0 (t₁ - δ))),
      (0 < switchingFunction P (p t) (x t) → u t = 0) ∧
        (switchingFunction P (p t) (x t) < 0 → u t = P.M) := by
  obtain ⟨p₀, p, hlift⟩ :=
    exists_isExtremalLift_of_isTimeOptimal P hopt hx₀ hx₀₁ ht₁ hN hbefore hδ hδt
  refine ⟨p, ?_⟩
  filter_upwards [hlift.minimizes] with t ht
  have hu := hopt.admissible.mem_Icc t
  have h₀ := ht 0 ⟨le_rfl, P.M_pos.le⟩
  have hM := ht P.M ⟨P.M_pos.le, le_rfl⟩
  simp only [hamiltonian, zero_mul, add_zero] at h₀ hM
  refine ⟨fun hΦ => le_antisymm ?_ hu.1, fun hΦ => le_antisymm hu.2 ?_⟩
  · by_contra hpos
    have := mul_pos (lt_of_not_ge hpos) hΦ
    linarith
  · by_contra hlt
    have := mul_pos (sub_pos.mpr (lt_of_not_ge hlt)) (neg_pos.mpr hΦ)
    nlinarith

-- An abnormal lift (`p₀ = 0`) has a covector that never vanishes on `[0, t₁ - δ]`.
example (P : Params) {x₀ : ℝ × ℝ} {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T t₁ δ : ℝ}
    (hopt : IsTimeOptimal P x₀ u x T) (hx₀ : x₀ ∈ preFailureRegion P) (hx₀₁ : 0 < x₀.1)
    (ht₁ : 0 < t₁) (hN : tumourVolume (x t₁) = P.Vc)
    (hbefore : ∀ t ∈ Ico 0 t₁, tumourVolume (x t) < P.Vc) (hδ : 0 < δ) (hδt : δ < t₁) :
    ∃ (p₀ : ℝ) (p : ℝ → ℝ × ℝ), 0 ≤ p₀ ∧ (p₀ = 0 → ∀ t ∈ Icc 0 (t₁ - δ), p t ≠ 0) ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 (t₁ - δ))), hamiltonian P p₀ (p t) (x t) (u t) = 0 := by
  obtain ⟨p₀, p, hlift⟩ :=
    exists_isExtremalLift_of_isTimeOptimal P hopt hx₀ hx₀₁ ht₁ hN hbefore hδ hδt
  refine ⟨p₀, p, hlift.p₀_nonneg, fun h₀ t ht => ?_, hlift.hamiltonian_eq_zero⟩
  exact (hlift.ne_zero t ht).resolve_left (not_not.mpr h₀)
