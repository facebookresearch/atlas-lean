/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Effective reproduction ratio with time-dependent interventions

The daily ratio is the spectral radius of the frozen next-generation matrix.
The nonsingular M-matrix threshold characterizes when the frozen linearization
is Hurwitz.

Source: B. Tang, N. L. Bragazzi, Q. Li, S. Tang, Y. Xiao and J. Wu,
"An updated estimation of the risk of transmission of the novel coronavirus
(2019-nCov)", Infectious Disease Modelling (2020), Methods,
"Time-dependent dynamic model", https://doi.org/10.1016/j.idm.2020.02.001,
PMCID PMC7029158.
-/

@[expose] public section

namespace WantedExt.Biology.EffectiveReproductionRatioWanted

open scoped Matrix
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

private theorem spectrum_upper_three (a b c x y z : ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ (!![a, x, y; 0, b, z; 0, 0, c] : Matrix (Fin 3) (Fin 3) ℂ) ↔
      μ = a ∨ μ = b ∨ μ = c := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet :
      (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) μ - !![a, x, y; 0, b, z; 0, 0, c]).det =
        (μ - a) * (μ - b) * (μ - c) := by
    simp [Matrix.det_fin_three, Matrix.algebraMap_matrix_apply]
  rw [hdet]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

private theorem transition_inverse (σ d γ ϱ : ℝ) (hσ : σ ≠ 0) (hd : d ≠ 0)
    (hγ : γ ≠ 0) :
    (!![σ, 0, 0; -σ * ϱ, d, 0; -σ * (1 - ϱ), 0, γ] :
      Matrix (Fin 3) (Fin 3) ℝ)⁻¹ =
      !![σ⁻¹, 0, 0; ϱ / d, d⁻¹, 0; (1 - ϱ) / γ, 0, γ⁻¹] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring

private theorem negative_transition_stable (σ d γ ϱ : ℝ) (hσ : 0 < σ)
    (hd : 0 < d) (hγ : 0 < γ) :
    ∀ μ ∈ spectrum ℂ ((-(!![σ, 0, 0; -σ * ϱ, d, 0; -σ * (1 - ϱ), 0, γ] :
      Matrix (Fin 3) (Fin 3) ℝ)).map (algebraMap ℝ ℂ)), μ.re < 0 := by
  intro μ hμ
  have he :
      ((-(!![σ, 0, 0; -σ * ϱ, d, 0; -σ * (1 - ϱ), 0, γ] :
        Matrix (Fin 3) (Fin 3) ℝ)).map (algebraMap ℝ ℂ)) =
      (!![-(σ : ℂ), (σ * ϱ : ℝ), (σ * (1 - ϱ) : ℝ);
          0, -(d : ℂ), 0; 0, 0, -(γ : ℂ)] : Matrix (Fin 3) (Fin 3) ℂ)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [he, Matrix.spectrum_transpose] at hμ
  rcases (spectrum_upper_three _ _ _ _ _ _ μ).1 hμ with h | h | h <;>
    simp only [h, Complex.neg_re, Complex.ofReal_re] <;> linarith

private theorem radius_first_row (a x y : ℝ) (ha : 0 ≤ a) :
    (spectralRadius ℂ ((!![a, x, y; 0, 0, 0; 0, 0, 0] :
      Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ))).toReal = a := by
  have he :
      ( (!![a, x, y; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)) =
      (!![(a : ℂ), (x : ℂ), (y : ℂ); 0, 0, 0; 0, 0, 0] :
        Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [he]
  have hs : spectrum ℂ (!![(a : ℂ), (x : ℂ), (y : ℂ); 0, 0, 0; 0, 0, 0] :
      Matrix (Fin 3) (Fin 3) ℂ) = {(a : ℂ), 0} := by
    ext μ
    rw [spectrum_upper_three]
    simp
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, hs, Set.union_singleton,
    iSup_insert, iSup_insert, iSup_singleton]
  simp [abs_of_nonneg ha]

private theorem radius_transmitting (b f σ d γ ϱ : ℝ) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hσ : 0 < σ) (hd : 0 < d) (hγ : 0 < γ) (hϱ : ϱ ∈ Set.Icc 0 1) :
    (spectralRadius ℂ (((!![0, b, f; 0, 0, 0; 0, 0, 0] :
      Matrix (Fin 3) (Fin 3) ℝ) *
      (!![σ, 0, 0; -σ * ϱ, d, 0; -σ * (1 - ϱ), 0, γ] :
        Matrix (Fin 3) (Fin 3) ℝ)⁻¹).map (algebraMap ℝ ℂ))).toReal =
      b * ϱ / d + f * (1 - ϱ) / γ := by
  rw [transition_inverse σ d γ ϱ hσ.ne' hd.ne' hγ.ne']
  have he :
      (!![0, b, f; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![σ⁻¹, 0, 0; ϱ / d, d⁻¹, 0; (1 - ϱ) / γ, 0, γ⁻¹] =
      !![b * ϱ / d + f * (1 - ϱ) / γ, b / d, f / γ; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, div_eq_mul_inv, mul_assoc]
  rw [he]
  apply radius_first_row
  exact add_nonneg (div_nonneg (mul_nonneg hb hϱ.1) hd.le)
    (div_nonneg (mul_nonneg hf (sub_nonneg.mpr hϱ.2)) hγ.le)

/-- **Effective daily reproduction ratio with time-dependent interventions.**
For each nonnegative time, the displayed daily ratio is the next-generation spectral
radius of the transmitting compartments `(E, I, A)` at disease-free susceptibility
`S₀`, with contact and symptomatic diagnosis rates frozen at that time. The matrices
`F` and `V` are the new-infection and transition Jacobians in this compartment order.
The ratio is less than one exactly when the frozen linearization `F - V` is Hurwitz,
the linear decline threshold for this subsystem.

The contact and diagnosis-delay intervention formulas are hypotheses, with `cb < c₀` and
`δI₀ < δIf`. The parameters satisfy `β ∈ [0, 1]`, `q ∈ [0, 1)`, `θ ≥ 0`, `ϱ ∈ [0, 1]`,
`σ > 0`, `α ≥ 0`, `γI > 0` and `γA > 0`, with `S₀ ≥ 0`, `0 ≤ c t` and `0 < δI t` for
`t ≥ 0`. The pointwise result needs no sign assumptions on the intervention speeds `r₁`
and `r₂`. Quarantine and hospital compartments do not transmit in this model.

Source: B. Tang, N. L. Bragazzi, Q. Li, S. Tang, Y. Xiao and J. Wu,
"An updated estimation of the risk of transmission of the novel coronavirus
(2019-nCov)", Infectious Disease Modelling (2020), Methods,
"Time-dependent dynamic model", https://doi.org/10.1016/j.idm.2020.02.001,
PMCID PMC7029158. -/
public theorem effectiveDailyReproductionRatio
    (β q θ ϱ σ α γI γA c₀ cb r₁ r₂ δI₀ δIf S₀ : ℝ)
    (c δI : ℝ → ℝ)
    (hβ : β ∈ Set.Icc 0 1) (hq : q ∈ Set.Ico 0 1)
    (hθ : 0 ≤ θ) (hϱ : ϱ ∈ Set.Icc 0 1)
    (hσ : 0 < σ) (hα : 0 ≤ α) (hγI : 0 < γI) (hγA : 0 < γA)
    (hS₀ : 0 ≤ S₀) (hfloor : cb < c₀) (hdiagnosisIncrease : δI₀ < δIf)
    (hcontact : ∀ t : ℝ, 0 ≤ t →
      c t = (c₀ - cb) * Real.exp (-r₁ * t) + cb)
    (hdiagnosisDelay : ∀ t : ℝ, 0 ≤ t →
      (δI t)⁻¹ = (δI₀⁻¹ - δIf⁻¹) * Real.exp (-r₂ * t) + δIf⁻¹)
    (hcontactNonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ c t)
    (hdiagnosisPos : ∀ t : ℝ, 0 ≤ t → 0 < δI t) :
    let Rd : ℝ → ℝ := fun t =>
      (β * ϱ * c t * (1 - q) / (δI t + α + γI) +
        β * c t * θ * (1 - ϱ) * (1 - q) / γA) * S₀
    let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
      !![0, β * c t * (1 - q) * S₀, β * c t * (1 - q) * S₀ * θ;
         0, 0, 0;
         0, 0, 0]
    let V : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
      !![σ, 0, 0;
         -σ * ϱ, δI t + α + γI, 0;
         -σ * (1 - ϱ), 0, γA]
    ∀ t : ℝ, 0 ≤ t →
      R0 (F t) (V t) = Rd t ∧
        (Rd t < 1 ↔ (F t - V t).IsHurwitz)
    := by
  have _ := hfloor
  have _ := hdiagnosisIncrease
  have _ := hcontact
  have _ := hdiagnosisDelay
  dsimp only
  intro t ht
  let b := β * c t * (1 - q) * S₀
  let d := δI t + α + γI
  let F : Matrix (Fin 3) (Fin 3) ℝ := !![0, b, b * θ; 0, 0, 0; 0, 0, 0]
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    !![σ, 0, 0; -σ * ϱ, d, 0; -σ * (1 - ϱ), 0, γA]
  let r := (β * ϱ * c t * (1 - q) / d +
    β * c t * θ * (1 - ϱ) * (1 - q) / γA) * S₀
  change R0 F V = r ∧ (r < 1 ↔ (F - V).IsHurwitz)
  have hd : 0 < d := by
    dsimp [d]
    linarith [hdiagnosisPos t ht]
  have hb : 0 ≤ b :=
    mul_nonneg (mul_nonneg (mul_nonneg hβ.1 (hcontactNonneg t ht))
      (sub_nonneg.mpr hq.2.le)) hS₀
  have hbθ : 0 ≤ b * θ := mul_nonneg hb hθ
  have hF : ∀ i j, 0 ≤ F i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [F, hb, hbθ]
  have hV : V.IsNonsingularMMatrix := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ne_eq,
          not_true_eq_false, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
          neg_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val, Std.le_refl,
          Left.neg_nonpos_iff, V] at hij ⊢
      · exact mul_nonneg hσ.le hϱ.1
      · exact mul_nonneg hσ.le (sub_nonneg.mpr hϱ.2)
    · exact negative_transition_stable σ d γA ϱ hσ hd hγA
  have hR : R0 F V = r := by
    change (spectralRadius ℂ ((F * V⁻¹).map (algebraMap ℝ ℂ))).toReal = r
    rw [radius_transmitting b (b * θ) σ d γA ϱ hb hbθ hσ hd hγA hϱ]
    dsimp [r, b, d]
    simp only [div_eq_mul_inv]
    ring
  refine ⟨hR, ?_⟩
  rw [← hR]
  exact (isHurwitz_sub_iff_R0_lt_one hF hV).symm

end WantedExt.Biology.EffectiveReproductionRatioWanted
