/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DegreeSIRDistributedDelay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! # Tests for the degree-based SIR model with distributed infectivity delay -/

namespace DomainsTest.Biology.Epidemiology.DegreeSIRDistributedDelay

open Domains.Biology.Epidemiology.DegreeSIRDistributedDelay MeasureTheory Set
open MathlibExt.Biology.Epidemiology

-- Two degree classes, of degrees 1 and 2, with equal weight, unit rates and no infectivity.
private noncomputable def ex : Parameters 2 where
  P := fun _ => 1 / 2
  P_nonneg := fun _ => by norm_num
  sum_P := by norm_num [Fin.sum_univ_two]
  β := 1
  μ := 1
  γ := 1
  β_pos := one_pos
  μ_pos := one_pos
  γ_pos := one_pos
  f := fun _ => 0
  f_nonneg := fun _ _ => le_rfl
  integrableOn_f := integrableOn_zero

-- The mean degree is `3/2`.
example : ex.meanDegree = 3 / 2 := by
  rw [Parameters.meanDegree_def, Fin.sum_univ_two, degree_def, degree_def]
  norm_num [ex]

-- With no infectivity the basic reproduction number is `0`.
private theorem ex_reproductionNumber : ex.reproductionNumber = 0 := by
  rw [Parameters.reproductionNumber_def, Parameters.kernelWeight_def]
  simp [ex]

-- So the disease-free state is the only equilibrium with nonnegative infected fractions.
example (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (hx : ex.IsSolution fun _ => x)
    (hI : ∀ k, 0 ≤ x.2 k) : x = diseaseFreeState :=
  ex.equilibria.2.1 (by rw [ex_reproductionNumber]; norm_num) x hx hI

-- The disease-free state is a constant solution.
example : ex.IsSolution fun _ => diseaseFreeState := ex.equilibria.1

-- Above the threshold there is exactly one endemic equilibrium.
example {n : ℕ} (p : Parameters n) (h : 1 < p.reproductionNumber) :
    ∃! x : (Fin n → ℝ) × (Fin n → ℝ),
      p.IsSolution (fun _ => x) ∧ (∀ k, 0 ≤ x.2 k) ∧ x ≠ diseaseFreeState := by
  obtain ⟨θ, -, -, -, hx⟩ := p.equilibria.2.2 h
  exact ⟨p.endemicState θ, (hx _).2 rfl, fun y hy => (hx y).1 hy⟩

-- Its prevalence increases strictly with the degree.
example {n : ℕ} (p : Parameters n) (h : 1 < p.reproductionNumber) :
    ∃ θ > 0, StrictMono fun k => (p.endemicState θ).2 k := by
  obtain ⟨θ, ⟨hθ, hfix⟩, -, -, -⟩ := p.equilibria.2.2 h
  exact ⟨θ, hθ, p.endemicState_infected_strictMono hθ hfix⟩

-- One degree class, of degree 1, with `β = 1`, `μ = γ = 1/4` and the kernel `f(τ) = e^{-τ/2}`, so
-- that `f̂ = 1` and `𝓡₀ = 2`.
private noncomputable def ex2 : Parameters 1 where
  P := fun _ => 1
  P_nonneg := fun _ => zero_le_one
  sum_P := by simp
  β := 1
  μ := 1 / 4
  γ := 1 / 4
  β_pos := one_pos
  μ_pos := by norm_num
  γ_pos := by norm_num
  f := fun τ => Real.exp (-(1 / 2) * τ)
  f_nonneg := fun _ _ => (Real.exp_pos _).le
  integrableOn_f :=
    (exp_neg_integrableOn_Ioi (-1) (by norm_num)).mono_set (Ici_subset_Ioi.2 (by norm_num))

private theorem ex2_kernelWeight : ex2.kernelWeight = 1 := by
  have h : ∀ τ : ℝ, ex2.f τ * Real.exp (-((ex2.μ + ex2.γ) * τ)) = Real.exp (-τ) := fun τ => by
    show Real.exp (-(1 / 2) * τ) * Real.exp (-((1 / 4 + 1 / 4) * τ)) = Real.exp (-τ)
    rw [← Real.exp_add]
    ring_nf
  rw [Parameters.kernelWeight_def]
  simp_rw [h]
  rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]

private theorem ex2_reproductionNumber : ex2.reproductionNumber = 2 := by
  rw [Parameters.reproductionNumber_def, ex2_kernelWeight, Parameters.secondMoment_def,
    Parameters.meanDegree_def]
  norm_num [ex2, degree_def]

-- The positive fixed point of `g` is `θ* = 1/4`.
private theorem ex2_fixedPointMap : ex2.fixedPointMap (1 / 4) = 1 / 4 := by
  rw [Parameters.fixedPointMap_def, ex2_kernelWeight]
  norm_num [ex2, Parameters.edgeWeight_def, Parameters.meanDegree_def, degree_def]

-- The endemic state at `θ* = 1/4` is `S = 1/2`, `I = 1/4`.
private theorem ex2_endemicState :
    ex2.endemicState (1 / 4) = (fun _ => 1 / 2, fun _ => 1 / 4) := by
  rw [Parameters.endemicState_def, ex2_kernelWeight]
  ext k <;> norm_num [ex2, degree_def]

-- It is a constant solution of the delay system.
example :
    ex2.IsSolution fun _ => ((fun _ => 1 / 2, fun _ => 1 / 4) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) := by
  rw [← ex2_endemicState, Parameters.isSolution_const_iff]
  exact ex2.equilibriumField_endemicState (by norm_num) ex2_fixedPointMap

-- Above the threshold, `equilibria` gives `S = 1/2`, `I = 1/4` as the only endemic equilibrium, and
-- its infected fraction is positive.
example : (∀ x : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      (ex2.IsSolution (fun _ => x) ∧ (∀ k, 0 ≤ x.2 k) ∧ x ≠ diseaseFreeState) ↔
        x = (fun _ => 1 / 2, fun _ => 1 / 4)) ∧
    ∀ k, 0 < (ex2.endemicState (1 / 4)).2 k := by
  obtain ⟨θ, -, huniq, hpos, hx⟩ :=
    ex2.equilibria.2.2 (by rw [ex2_reproductionNumber]; norm_num)
  rw [← huniq (1 / 4) (by norm_num) ex2_fixedPointMap] at hx hpos
  rw [ex2_endemicState] at hx
  exact ⟨hx, hpos⟩

-- The fixed-point map has slope `𝓡₀` at `0`, and `𝓡₀` is the next-generation value.
example {n : ℕ} (p : Parameters n) : HasDerivAt p.fixedPointMap p.reproductionNumber 0 :=
  p.hasDerivAt_fixedPointMap_zero

example {n : ℕ} (p : Parameters n) :
    NextGenerationMatrix.R0 p.newInfectionMatrix ((p.μ + p.γ) • 1) = p.reproductionNumber :=
  p.R0_eq

end DomainsTest.Biology.Epidemiology.DegreeSIRDistributedDelay
