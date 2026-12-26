/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.TwoDoseMeaslesThreshold
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs


/-!
# Endemic equilibrium of the two-dose SVEIR measles model

`WantedExt.Biology.TwoDoseMeaslesEndemicWanted.endemicState` gives the endemic state,
`WantedExt.Biology.TwoDoseMeaslesEndemicWanted.jacobian` its Jacobian, and
`WantedExt.Biology.TwoDoseMeaslesEndemicWanted.endemicQuartic` the monic quartic factor.

## Main results

`WantedExt.Biology.TwoDoseMeaslesEndemicWanted.endemic_equilibrium` proves the reproduction
number formula, the threshold for existence, uniqueness and feasibility of the endemic state,
and the characteristic polynomial and complex spectrum. It assumes admissible parameters and
strictly positive first-dose waning. It makes no local stability claim.

## References

M. A. Kuddus, M. Mohiuddin, A. Rahman, "Mathematical analysis of a measles transmission dynamics
model in Bangladesh with double dose vaccination", Scientific Reports 11 (2021), 16571;
endemic equilibrium Eq. (15), Lemma 2 and the characteristic polynomial Eqs. (16) and (17).
https://doi.org/10.1038/s41598-021-95913-8 (PMCID: PMC8368032).
-/

@[expose] public section

namespace WantedExt.Biology.TwoDoseMeaslesEndemicWanted

open WantedExt.Biology.TwoDoseMeaslesThresholdWanted
open Polynomial

/-- **Endemic state of the two-dose SVEIR measles model.** In the coordinate order
`(S, V₁, V₂, E, I)`: `S* = (α+μ)(γ+δ+μ)/(αβ)`, `V₁* = ηS*/(ρ+σ+μ)`,
`V₂* = σηS*/((ω+μ)(ρ+σ+μ))`, `E* = (γ+δ+μ)I*/α` and `I* = (R₀ − 1)D/(β(ρ+σ+μ))`, where
`D = (η+μ)(ρ+σ+μ) − ρη` and `R₀` is the model's reproduction number. This corrects
Kuddus, Mohiuddin and Rahman (2021), Eq. (15), which prints `ρ+δ+μ` for `ρ+σ+μ` in `V₁*`
and `V₂*` and omits the factor `1/β` in `E*` and `I*`. -/
noncomputable def endemicState (P : Params) : State :=
  let S := (P.α + P.μ) * (P.γ + P.δ + P.μ) / (P.α * P.β)
  let I := (P.R0 - 1) * P.D / (P.β * (P.ρ + P.σ + P.μ))
  ![S,
    P.η * S / (P.ρ + P.σ + P.μ),
    P.σ * P.η * S / ((P.ω + P.μ) * (P.ρ + P.σ + P.μ)),
    (P.γ + P.δ + P.μ) * I / P.α,
    I]

/-- The Jacobian of the model's vector field in the standard coordinate basis. -/
noncomputable def jacobian (P : Params) (x : State) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (fderiv ℝ P.field x (Pi.single j 1)) i

/-- **Monic quartic with given coefficients.** The polynomial
`X⁴ + a₃X³ + a₂X² + a₁X + a₀` with real coefficients `a₀, a₁, a₂, a₃`. -/
noncomputable def endemicQuartic (a₀ a₁ a₂ a₃ : ℝ) : Polynomial ℝ :=
  X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

private theorem denominator_pos (P : Params) (hP : P.Admissible) : 0 < P.D := by
  have hb : 0 < P.ρ + P.σ + P.μ := by linarith [hP.ρ_nonneg, hP.σ_pos, hP.μ_pos]
  have hd : P.D = P.η * (P.σ + P.μ) + P.μ * (P.ρ + P.σ + P.μ) := by
    unfold Params.D
    ring
  rw [hd]
  exact add_pos (mul_pos hP.η_pos (add_pos hP.σ_pos hP.μ_pos)) (mul_pos hP.μ_pos hb)

private theorem reproduction_number (P : Params) (hP : P.Admissible) :
    P.R0 = P.α * P.β * P.diseaseFree 0 /
      ((P.α + P.μ) * (P.γ + P.δ + P.μ)) := by
  have ha : 0 < P.α + P.μ := add_pos hP.α_pos hP.μ_pos
  have hb : 0 < P.γ + P.δ + P.μ := by linarith [hP.γ_pos, hP.δ_nonneg, hP.μ_pos]
  have hc : 0 < P.ρ + P.σ + P.μ := by linarith [hP.ρ_nonneg, hP.σ_pos, hP.μ_pos]
  have hs : 0 < P.diseaseFree 0 := by
    simpa [Params.diseaseFree] using div_pos (mul_pos (mul_pos hP.μ_pos hP.N_pos) hc)
      (denominator_pos P hP)
  let r := P.α * P.β * P.diseaseFree 0 / ((P.α + P.μ) * (P.γ + P.δ + P.μ))
  have hr : 0 < r := div_pos (mul_pos (mul_pos hP.α_pos hP.β_pos) hs) (mul_pos ha hb)
  have hinv : P.V⁻¹ = !![(P.α + P.μ)⁻¹, 0;
      P.α / ((P.α + P.μ) * (P.γ + P.δ + P.μ)), (P.γ + P.δ + P.μ)⁻¹] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Params.V, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp; ring
  have hk : P.F * P.V⁻¹ = !![r, P.β * P.diseaseFree 0 / (P.γ + P.δ + P.μ); 0, 0] := by
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Params.F, Matrix.mul_apply, Fin.sum_univ_two, r, div_eq_mul_inv]; ring
  have hpoly : ((P.F * P.V⁻¹).map (algebraMap ℝ ℂ)).charpoly =
      (X - C (r : ℂ)) * X := by
    rw [hk, Matrix.charpoly_fin_two]
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.map_apply]
    ring
  have hspec : spectrum ℂ ((P.F * P.V⁻¹).map (algebraMap ℝ ℂ)) = {(r : ℂ), 0} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hpoly]
    simp [Polynomial.IsRoot, sub_eq_zero]
  change (spectralRadius ℂ ((P.F * P.V⁻¹).map (algebraMap ℝ ℂ))).toReal = r
  rw [spectralRadius_eq_of_unital, hspec]
  simp [iSup_or, iSup_sup_eq, eNorm_eq_nnNorm, Complex.nnNorm_real,
    Real.nnNorm_of_nonneg hr.le]

private theorem stationary_form (P : Params) (hP : P.Admissible)
    (e : State) (he : P.field e = 0) (hi : 0 < e 4) : e = endemicState P := by
  have ha : 0 < P.α + P.μ := add_pos hP.α_pos hP.μ_pos
  have hb : 0 < P.γ + P.δ + P.μ := by linarith [hP.γ_pos, hP.δ_nonneg, hP.μ_pos]
  have hc : 0 < P.ρ + P.σ + P.μ := by linarith [hP.ρ_nonneg, hP.σ_pos, hP.μ_pos]
  have hw : 0 < P.ω + P.μ := add_pos hP.ω_pos hP.μ_pos
  have hd := denominator_pos P hP
  have h0 := congr_fun he 0
  have h1 := congr_fun he 1
  have h2 := congr_fun he 2
  have h3 := congr_fun he 3
  have h4 := congr_fun he 4
  simp only [Params.field, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  have hSprod : (P.α * P.β * e 0 - (P.α + P.μ) * (P.γ + P.δ + P.μ)) * e 4 = 0 := by
    linear_combination P.α * h3 + (P.α + P.μ) * h4
  have hS : e 0 = (P.α + P.μ) * (P.γ + P.δ + P.μ) / (P.α * P.β) := by
    apply (eq_div_iff (mul_pos hP.α_pos hP.β_pos).ne').2
    have := (mul_eq_zero.mp hSprod).resolve_right hi.ne'
    nlinarith
  have hV1 : e 1 = P.η * e 0 / (P.ρ + P.σ + P.μ) := by
    apply (eq_div_iff hc.ne').2
    nlinarith [h1]
  have hV2 : e 2 = P.σ * P.η * e 0 / ((P.ω + P.μ) * (P.ρ + P.σ + P.μ)) := by
    rw [hV1] at h2
    apply (eq_div_iff (mul_pos hw hc).ne').2
    field_simp at h2
    nlinarith [h2]
  have hE : e 3 = (P.γ + P.δ + P.μ) * e 4 / P.α := by
    apply (eq_div_iff hP.α_pos.ne').2
    nlinarith [h4]
  have hI : e 4 = (P.R0 - 1) * P.D / (P.β * (P.ρ + P.σ + P.μ)) := by
    rw [hV1, hS] at h0
    rw [reproduction_number P hP, Params.diseaseFree]
    simp only [Matrix.cons_val_zero]
    apply (eq_div_iff (mul_pos hP.β_pos hc).ne').2
    field_simp [ha.ne', hb.ne', hc.ne', hP.α_pos.ne', hP.β_pos.ne', hd.ne'] at h0 ⊢
    dsimp only [Params.D] at h0 ⊢
    linear_combination -h0
  funext i
  fin_cases i <;> simp [endemicState, ← hS, ← hV1, ← hV2, ← hE, ← hI]

private theorem endemic_infectious_pos (P : Params) (hP : P.Admissible)
    (hR : 1 < P.R0) : 0 < endemicState P 4 := by
  have hc : 0 < P.ρ + P.σ + P.μ := by linarith [hP.ρ_nonneg, hP.σ_pos, hP.μ_pos]
  simpa [endemicState] using div_pos (mul_pos (sub_pos.mpr hR) (denominator_pos P hP))
    (mul_pos hP.β_pos hc)

private theorem endemic_stationary (P : Params) (hP : P.Admissible) :
    P.field (endemicState P) = 0 := by
  have ha : 0 < P.α + P.μ := add_pos hP.α_pos hP.μ_pos
  have hb : 0 < P.γ + P.δ + P.μ := by linarith [hP.γ_pos, hP.δ_nonneg, hP.μ_pos]
  have hc : 0 < P.ρ + P.σ + P.μ := by linarith [hP.ρ_nonneg, hP.σ_pos, hP.μ_pos]
  have hw : 0 < P.ω + P.μ := add_pos hP.ω_pos hP.μ_pos
  have hd := denominator_pos P hP
  funext i
  fin_cases i
  all_goals simp [Params.field, endemicState, reproduction_number P hP, Params.diseaseFree]
  all_goals field_simp [ha.ne', hb.ne', hc.ne', hw.ne', hd.ne', hP.α_pos.ne', hP.β_pos.ne']
  all_goals simp [Params.D]
  ring

private theorem endemic_threshold (P : Params) (hP : P.Admissible) :
    ((∃ e : State, P.field e = 0 ∧ 0 < e 4) ↔ 1 < P.R0) := by
  constructor
  · rintro ⟨e, he, hi⟩
    rw [stationary_form P hP e he hi] at hi
    change 0 < (P.R0 - 1) * P.D / (P.β * (P.ρ + P.σ + P.μ)) at hi
    have hc : 0 < P.ρ + P.σ + P.μ := by linarith [hP.ρ_nonneg, hP.σ_pos, hP.μ_pos]
    have hn := (div_pos_iff_of_pos_right (mul_pos hP.β_pos hc)).mp hi
    have := (mul_pos_iff_of_pos_right (denominator_pos P hP)).mp hn
    linarith
  · intro hR
    exact ⟨endemicState P, endemic_stationary P hP, endemic_infectious_pos P hP hR⟩

private theorem stationary_feasible (P : Params) (hP : P.Admissible) (e : State)
    (he : P.field e = 0) (hne : ∀ i, 0 ≤ e i) : e ∈ P.feasible := by
  refine ⟨hne, ?_⟩
  have h0 := congr_fun he 0
  have h1 := congr_fun he 1
  have h2 := congr_fun he 2
  have h3 := congr_fun he 3
  have h4 := congr_fun he 4
  simp only [Params.field, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  have hsum : P.μ * (P.N - (e 0 + e 1 + e 2 + e 3 + e 4)) =
      P.ω * e 2 + (P.γ + P.δ) * e 4 := by
    linear_combination h0 + h1 + h2 + h3 + h4
  have hn : 0 ≤ P.μ * (P.N - (e 0 + e 1 + e 2 + e 3 + e 4)) := by
    rw [hsum]
    exact add_nonneg (mul_nonneg hP.ω_pos.le (hne 2))
      (mul_nonneg (add_nonneg hP.γ_pos.le hP.δ_nonneg) (hne 4))
  have := (mul_nonneg_iff_of_pos_left hP.μ_pos).mp hn
  linarith

private theorem endemic_feasible (P : Params) (hP : P.Admissible) (hR : 1 < P.R0) :
    endemicState P ∈ P.feasible := by
  apply stationary_feasible P hP _ (endemic_stationary P hP)
  have ha : 0 < P.α + P.μ := add_pos hP.α_pos hP.μ_pos
  have hb : 0 < P.γ + P.δ + P.μ := by linarith [hP.γ_pos, hP.δ_nonneg, hP.μ_pos]
  have hc : 0 < P.ρ + P.σ + P.μ := by linarith [hP.ρ_nonneg, hP.σ_pos, hP.μ_pos]
  have hw : 0 < P.ω + P.μ := add_pos hP.ω_pos hP.μ_pos
  have hS : 0 < endemicState P 0 := by
    simpa [endemicState] using div_pos (mul_pos ha hb) (mul_pos hP.α_pos hP.β_pos)
  have hI := endemic_infectious_pos P hP hR
  intro i
  fin_cases i
  · exact hS.le
  · simpa [endemicState] using (div_pos (mul_pos hP.η_pos hS) hc).le
  · simpa [endemicState] using (div_pos (mul_pos (mul_pos hP.σ_pos hP.η_pos) hS)
      (mul_pos hw hc)).le
  · simpa [endemicState] using (div_pos (mul_pos hb hI) hP.α_pos).le
  · exact hI.le

private theorem susceptible_ratio (P : Params) (hP : P.Admissible) :
    endemicState P 0 = P.diseaseFree 0 / P.R0 := by
  have ha : 0 < P.α + P.μ := add_pos hP.α_pos hP.μ_pos
  have hb : 0 < P.γ + P.δ + P.μ := by linarith [hP.γ_pos, hP.δ_nonneg, hP.μ_pos]
  have hc : 0 < P.ρ + P.σ + P.μ := by linarith [hP.ρ_nonneg, hP.σ_pos, hP.μ_pos]
  have hd := denominator_pos P hP
  simp [endemicState, reproduction_number P hP, Params.diseaseFree]
  field_simp [ha.ne', hb.ne', hc.ne', hd.ne', hP.μ_pos.ne', hP.N_pos.ne',
    hP.α_pos.ne', hP.β_pos.ne']

private theorem jacobian_eq (P : Params) (x : State) :
    jacobian P x =
      !![-(P.β * x 4 + P.η + P.μ), P.ρ, 0, 0, -P.β * x 0;
        P.η, -(P.ρ + P.σ + P.μ), 0, 0, 0;
        0, P.σ, -(P.ω + P.μ), 0, 0;
        P.β * x 4, 0, 0, -(P.α + P.μ), P.β * x 0;
        0, 0, 0, P.α, -(P.γ + P.δ + P.μ)] := by
  have hdiff : DifferentiableAt ℝ P.field x := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;>
      simp only [Params.field, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  have hproj (i : Fin 5) : fderiv ℝ (fun y : State => y i) x = ContinuousLinearMap.proj i :=
    (hasFDerivAt_apply i x).fderiv
  ext i j
  have h := congrArg (fun f : State →L[ℝ] ℝ => f (Pi.single j 1)) (fderiv_apply hdiff i)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h
  change (fderiv ℝ P.field x (Pi.single j 1)) i = _
  rw [← h]
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [Params.field, fderiv_fun_sub, fderiv_fun_add,
      fderiv_fun_mul, hproj, Pi.single_apply] <;> ring

private theorem sparse_charpoly (t c w a b k d α ρ η σ : ℝ) :
    (!![-t, ρ, 0, 0, -d;
      η, -c, 0, 0, 0;
      0, σ, -w, 0, 0;
      k, 0, 0, -a, d;
      0, 0, 0, α, -b] : Matrix (Fin 5) (Fin 5) ℝ).charpoly =
    (X + C w) *
      (((X + C t) * (X + C c) - C (ρ * η)) *
        ((X + C a) * (X + C b) - C (α * d)) + C (α * d * k) * (X + C c)) := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Matrix.submatrix, Matrix.diagonal_apply, Fin.succAbove]
  ring

private theorem spectrum_factor (M : Matrix (Fin 5) (Fin 5) ℝ) (w : ℝ)
    (q : Polynomial ℝ) (h : M.charpoly = (X + C w) * q) :
    spectrum ℂ (M.map (algebraMap ℝ ℂ)) =
      {-((w : ℝ) : ℂ)} ∪ {z : ℂ | (q.map (algebraMap ℝ ℂ)).IsRoot z} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, h]
  simp [Polynomial.IsRoot, eq_neg_iff_add_eq_zero]

private theorem endemic_spectral (P : Params) (hP : P.Admissible) (hρ : 0 < P.ρ)
    (hR : 1 < P.R0) :
    ∃ a₀ a₁ a₂ a₃ : ℝ,
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
      (jacobian P (endemicState P)).charpoly =
        (X + C (P.ω + P.μ)) * endemicQuartic a₀ a₁ a₂ a₃ ∧
      a₀ = P.β * (P.α + P.μ) * (P.γ + P.δ + P.μ) *
        (P.ρ + P.σ + P.μ) * endemicState P 4 ∧
      a₃ = P.β * endemicState P 4 + (P.η + P.μ) + (P.ρ + P.σ + P.μ) +
        (P.α + P.μ) + (P.γ + P.δ + P.μ) ∧
      spectrum ℂ ((jacobian P (endemicState P)).map (algebraMap ℝ ℂ)) =
        {-((P.ω + P.μ : ℝ) : ℂ)} ∪
          {z : ℂ | ((endemicQuartic a₀ a₁ a₂ a₃).map (algebraMap ℝ ℂ)).IsRoot z} := by
  let a := P.α + P.μ
  let b := P.γ + P.δ + P.μ
  let c := P.ρ + P.σ + P.μ
  let k := P.β * endemicState P 4
  let t := k + P.η + P.μ
  let a₀ := k * a * b * c
  let a₁ := (a + b) * (P.D + k * c) + k * a * b
  let a₂ := P.D + k * c + (a + b) * (t + c)
  let a₃ := t + c + a + b
  have ha : 0 < a := add_pos hP.α_pos hP.μ_pos
  have hb : 0 < b := by dsimp [b]; linarith [hP.γ_pos, hP.δ_nonneg, hP.μ_pos]
  have hc : 0 < c := add_pos (add_pos hρ hP.σ_pos) hP.μ_pos
  have hk : 0 < k := mul_pos hP.β_pos (endemic_infectious_pos P hP hR)
  have ht : 0 < t := add_pos (add_pos hk hP.η_pos) hP.μ_pos
  have hDk : 0 < P.D + k * c := add_pos (denominator_pos P hP) (mul_pos hk hc)
  have hs : P.α * (P.β * endemicState P 0) = a * b := by
    dsimp [endemicState, a, b]
    field_simp [hP.α_pos.ne', hP.β_pos.ne']
  have hpoly : (jacobian P (endemicState P)).charpoly =
      (X + C (P.ω + P.μ)) * endemicQuartic a₀ a₁ a₂ a₃ := by
    rw [jacobian_eq]
    simp only [neg_mul]
    rw [sparse_charpoly, hs]
    dsimp only [a₀, a₁, a₂, a₃, a, b, c, k, t]
    simp only [endemicQuartic, Params.D, map_add, map_mul, map_sub]
    ring
  refine ⟨a₀, a₁, a₂, a₃, mul_pos (mul_pos (mul_pos hk ha) hb) hc,
    add_pos (mul_pos (add_pos ha hb) hDk) (mul_pos (mul_pos hk ha) hb),
    add_pos hDk (mul_pos (add_pos ha hb) (add_pos ht hc)),
    add_pos (add_pos (add_pos ht hc) ha) hb, hpoly, ?_, ?_,
    spectrum_factor _ _ _ hpoly⟩
  · dsimp [a₀, a, b, c, k]
    ring
  · dsimp [a₃, a, b, c, k, t]
    ring

/-- **Endemic equilibrium of the two-dose SVEIR measles model.** For positive
`N, μ, η, ρ, σ, ω, β, α, γ` and nonnegative `δ`, an equilibrium with `I > 0`
exists exactly when the next-generation reproduction number exceeds one, and is
unique. Its coordinates are `endemicState`; in particular `S* = S⁰ / R₀`.
The vaccination denominators use `ρ + σ + μ`, and both `I*` and `E*` include the
factor `1 / β`, correcting the source's Eq. (15).

At this equilibrium the characteristic polynomial factors into `λ + ω + μ`
and a monic quartic with strictly positive coefficients and the displayed
constant and cubic coefficients. Its complex spectrum consists of `-(ω + μ)`
and the quartic's roots. The additional hypothesis `ρ > 0` matches the source's
setting, since `Params.Admissible` also permits `ρ = 0`.

Coefficient positivity alone does not establish local asymptotic stability.
The quartic Routh–Hurwitz conditions additionally require `a₃ * a₂ > a₁` and
`a₃ * a₂ * a₁ > a₁ ^ 2 + a₃ ^ 2 * a₀`; these inequalities are not checked in
the source and no stability conclusion is asserted here.

Source: M. A. Kuddus, M. Mohiuddin and A. Rahman, "Mathematical analysis of a
measles transmission dynamics model in Bangladesh with double dose vaccination",
Scientific Reports 11 (2021), 16571, Eq. (15), Lemma 2 and Eqs. (16)–(17).
https://doi.org/10.1038/s41598-021-95913-8 -/
public theorem endemic_equilibrium (P : Params) (hP : P.Admissible)
    (hρ : 0 < P.ρ) :
    0 < P.D ∧
    P.R0 = P.α * P.β * P.diseaseFree 0 /
      ((P.α + P.μ) * (P.γ + P.δ + P.μ)) ∧
    ((∃ e : State, P.field e = 0 ∧ 0 < e 4) ↔ 1 < P.R0) ∧
    (∀ e : State, P.field e = 0 → 0 < e 4 → e = endemicState P) ∧
    (1 < P.R0 →
      P.field (endemicState P) = 0 ∧
      0 < endemicState P 4 ∧
      endemicState P ∈ P.feasible ∧
      endemicState P 0 = P.diseaseFree 0 / P.R0 ∧
      ∃ a₀ a₁ a₂ a₃ : ℝ,
        0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
        (jacobian P (endemicState P)).charpoly =
          (X + C (P.ω + P.μ)) * endemicQuartic a₀ a₁ a₂ a₃ ∧
        a₀ = P.β * (P.α + P.μ) * (P.γ + P.δ + P.μ) *
          (P.ρ + P.σ + P.μ) * endemicState P 4 ∧
        a₃ = P.β * endemicState P 4 + (P.η + P.μ) + (P.ρ + P.σ + P.μ) +
          (P.α + P.μ) + (P.γ + P.δ + P.μ) ∧
        spectrum ℂ ((jacobian P (endemicState P)).map (algebraMap ℝ ℂ)) =
          {-((P.ω + P.μ : ℝ) : ℂ)} ∪
            {z : ℂ | ((endemicQuartic a₀ a₁ a₂ a₃).map (algebraMap ℝ ℂ)).IsRoot z})
    := by
  refine ⟨denominator_pos P hP, reproduction_number P hP, endemic_threshold P hP,
    stationary_form P hP, ?_⟩
  intro hR
  exact ⟨endemic_stationary P hP, endemic_infectious_pos P hP hR,
    endemic_feasible P hP hR, susceptible_ratio P hP, endemic_spectral P hP hρ hR⟩

end WantedExt.Biology.TwoDoseMeaslesEndemicWanted
