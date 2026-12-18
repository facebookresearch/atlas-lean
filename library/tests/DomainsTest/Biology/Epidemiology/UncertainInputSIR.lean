/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.UncertainInputSIR
import MathlibExt.Probability.Distributions.Uniform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for SIR epidemics with uncertain inputs

* The early-phase prevalence starts at `I₀` and has derivative `(b S₀ - γ) I₀` at `t = 0`.
* For a contact-rate input `z` uniform on `[-1, 1]` (the law `volume[|Icc (-1) 1]` with `z = id`),
  the expected early-phase prevalence is `I₀ e^{(β S₀ - γ) t} sinh (α S₀ t) / (α S₀ t)`, and for
  `α, S₀, t, I₀ > 0` it exceeds the prevalence `I₀ e^{(β S₀ - γ) t}` of the mean contact rate.
* For the same `z` as an initial-data input, the expected early-phase prevalence is
  `I₀ e^{(β S₀ - γ) t}`, since `z` has mean `0`.
* The hypothesis that `z` is not almost surely constant cannot be dropped: for `z = 0` the
  correction factor is `1`.
* Two explicit SIR solutions, a disease-free state `(1, 0, 0)` and the state
  `(0, e^{-γ t}, 1 - e^{-γ t})`, with weights `1/2`, give the detected/undetected system; two
  disease-free states, with weights `1/3` and `2/3`, give the system for a finite type, whose mean
  infective fraction stays at `0`; and the weighted mean susceptible fraction of two disease-free
  states with positive susceptible fractions is positive.
-/

open MeasureTheory ProbabilityTheory Real Set
open MeasureTheory.pdf MathlibExt.Biology.Epidemiology
open Domains.Biology.Epidemiology.UncertainInputSIR

namespace DomainsTest.Biology.Epidemiology.UncertainInputSIR

example (b γ S₀ I₀ : ℝ) : earlyPrevalence b γ S₀ I₀ 0 = I₀ :=
  earlyPrevalence_zero b γ S₀ I₀

example (b γ S₀ I₀ : ℝ) : HasDerivAt (earlyPrevalence b γ S₀ I₀) ((b * S₀ - γ) * I₀) 0 := by
  simpa [earlyPrevalence_zero] using hasDerivAt_earlyPrevalence b γ S₀ I₀ 0

/-! ### A contact-rate input uniform on `[-1, 1]` -/

private theorem law : IsUniform (id : ℝ → ℝ) (Icc (-1) 1) (volume[|Icc (-1) 1]) :=
  IsUniform.cond

private instance : IsProbabilityMeasure (volume[|Icc (-1 : ℝ) 1]) :=
  law.isProbabilityMeasure (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

private theorem integrableOn_cond {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (volume[|Icc (-1 : ℝ) 1]) :=
  hf.integrableOn_Icc.smul_measure (by simp [Real.volume_Icc])

private theorem mean_zero : ∫ x, x ∂volume[|Icc (-1 : ℝ) 1] = 0 := by
  have h := IsUniform.integral_of_Icc (by norm_num) law
  norm_num at h ⊢
  exact h

private theorem not_const : ¬∃ c, (id : ℝ → ℝ) =ᵐ[volume[|Icc (-1 : ℝ) 1]] fun _ => c := by
  rintro ⟨c, hc⟩
  have hvar : Var[id; volume[|Icc (-1 : ℝ) 1]] = 0 := by
    rw [variance_congr hc]
    have h0 := variance_const_add (μ := volume[|Icc (-1 : ℝ) 1])
      (aestronglyMeasurable_const (b := (0 : ℝ))) c
    simp only [add_zero] at h0
    rw [h0]
    exact variance_zero _
  have h := IsUniform.variance_of_Icc (by norm_num) law
  rw [hvar] at h
  norm_num at h

-- The expected early-phase prevalence for the uniform contact-rate input (items 1 and 2).
example (β α γ S₀ I₀ t : ℝ) (hc : α * S₀ * t ≠ 0) :
    ∫ x, earlyPrevalence (β + α * x) γ S₀ I₀ t ∂volume[|Icc (-1 : ℝ) 1] =
      I₀ * exp ((β * S₀ - γ) * t) * (sinh (α * S₀ * t) / (α * S₀ * t)) := by
  obtain ⟨⟨h1, -⟩, ⟨-, hu⟩, -⟩ :=
    expected_sir_with_uncertain_inputs (volume[|Icc (-1 : ℝ) 1]) id β α γ S₀ I₀
  simp only [id] at h1
  rw [← hu law t hc]
  exact h1 t

-- For `α, S₀, t, I₀ > 0`, uncertainty in the contact rate raises the expected early-phase
-- prevalence above that of the mean contact rate `β` (item 2).
example (β α γ S₀ I₀ t : ℝ) (hα : 0 < α) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (ht : 0 < t) :
    earlyPrevalence β γ S₀ I₀ t <
      ∫ x, earlyPrevalence (β + α * x) γ S₀ I₀ t ∂volume[|Icc (-1 : ℝ) 1] := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ :=
    expected_sir_with_uncertain_inputs (volume[|Icc (-1 : ℝ) 1]) id β α γ S₀ I₀
  simp only [id] at h1
  have hW := (h2 hα hS₀ (integrableOn_cond continuous_id) mean_zero not_const t ht).2
    (integrableOn_cond (by fun_prop))
  rw [h1 t, earlyPrevalence]
  exact lt_mul_of_one_lt_right (mul_pos hI₀ (exp_pos _)) hW

-- The same input entering the initial data leaves the expected prevalence at that of the mean
-- initial prevalence `I₀` (item 3).
example (β γ S₀ I₀ μ t : ℝ) :
    ∫ x, earlyPrevalence β γ S₀ (I₀ + μ * x) t ∂volume[|Icc (-1 : ℝ) 1] =
      I₀ * exp ((β * S₀ - γ) * t) := by
  obtain ⟨-, -, h3, -⟩ :=
    expected_sir_with_uncertain_inputs (volume[|Icc (-1 : ℝ) 1]) id β 0 γ S₀ I₀
  have h := h3 (integrableOn_cond continuous_id) μ t
  simp only [id] at h
  rw [h, mean_zero, mul_zero, add_zero]

-- Without the hypothesis that `z` is not almost surely constant, item 2 fails: for `z = 0` the
-- correction factor is `1`.
example (α S₀ t : ℝ) : mgf (fun _ : ℝ ↦ (0 : ℝ)) (volume[|Icc (-1 : ℝ) 1]) (α * S₀ * t) = 1 := by
  simp [mgf]

/-! ### Two explicit SIR realizations -/

private theorem disease_free (b g N s : ℝ) :
    SIR.IsSolution b g N (fun _ => s) (fun _ => 0) (fun _ => 0) where
  hasDerivAt_susceptible t _ := by simpa using hasDerivAt_const t s
  hasDerivAt_infected t _ := by simpa using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_removed t _ := by simpa using hasDerivAt_const t (0 : ℝ)

private theorem no_susceptible (b g N : ℝ) :
    SIR.IsSolution b g N (fun _ => 0) (fun t => exp (-(g * t))) (fun t => 1 - exp (-(g * t)))
    where
  hasDerivAt_susceptible t _ := by simpa using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_infected t _ := by
    have h : HasDerivAt (fun s : ℝ => -(g * s)) (-g) t := by
      have h' := (hasDerivAt_id t).const_mul (-g)
      simp only [id, mul_one] at h'
      convert h' using 1
      ext s
      ring
    convert h.exp using 1
    ring
  hasDerivAt_removed t _ := by
    have h : HasDerivAt (fun s : ℝ => -(g * s)) (-g) t := by
      have h' := (hasDerivAt_id t).const_mul (-g)
      simp only [id, mul_one] at h'
      convert h' using 1
      ext s
      ring
    convert h.exp.const_sub 1 using 1
    ring

-- The undetected class `I_u = I₂ / 2` of the two-realization system decays at rate `g₂`
-- (item 4).
example (b₁ g₁ b₂ g₂ N t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => 1 / 2 * exp (-(g₂ * s)))
      ((1 / 2 * 1 + 1 / 2 * 0) * (0 * b₂ / (1 / 2 * 1 + 1 / 2 * 0)) *
          (1 / 2 * exp (-(g₂ * t))) / N - g₂ * (1 / 2 * exp (-(g₂ * t)))) t := by
  obtain ⟨-, -, -, -, htwo⟩ :=
    expected_sir_with_uncertain_inputs (volume[|Icc (-1 : ℝ) 1]) id 0 0 0 0 0
  obtain ⟨-, -, hIu, -⟩ := htwo (1 / 2) (1 / 2) b₁ b₂ g₁ g₂ N _ _ _ _ _ _
    (disease_free b₁ g₁ N 1) (no_susceptible b₂ g₂ N) t ht (by norm_num)
  exact hIu

-- The mean infective fraction of two disease-free realizations stays at `0`, while the mean
-- susceptible fraction is positive (item 4 for a finite type).
example (b g : Fin 2 → ℝ) (N t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => ∑ k : Fin 2, ![1 / 3, 2 / 3] k * (fun _ _ => (0 : ℝ)) k s) 0 t := by
  obtain ⟨-, -, -, hfin, -⟩ :=
    expected_sir_with_uncertain_inputs (volume[|Icc (-1 : ℝ) 1]) id 0 0 0 0 0
  obtain ⟨-, hI, -, -⟩ := hfin (Fin 2) ![1 / 3, 2 / 3] b g N
    ![fun _ => 1, fun _ => 2] (fun _ _ => 0) (fun _ _ => 0)
    (fun k => by fin_cases k <;> exact disease_free _ _ _ _) t ht
    (by simp [Fin.sum_univ_two]; norm_num)
  simpa using hI

-- With weights `1/3` and `2/3` and positive initial susceptible fractions, the weighted mean
-- susceptible fraction is positive.
example (b g : Fin 2 → ℝ) (N t : ℝ) (ht : 0 ≤ t) :
    0 < ∑ k : Fin 2, ![1 / 3, 2 / 3] k * ![fun _ : ℝ => (1 : ℝ), fun _ => 2] k t :=
  sum_mul_susceptible_pos (b := b) (g := g) (N := N) (I := fun _ _ => 0) (R := fun _ _ => 0)
    (fun k => by fin_cases k <;> exact disease_free _ _ _ _)
    (fun k => by fin_cases k <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    (fun k => by fin_cases k <;> norm_num) ht

end DomainsTest.Biology.Epidemiology.UncertainInputSIR
