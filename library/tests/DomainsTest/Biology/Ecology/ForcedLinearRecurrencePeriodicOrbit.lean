/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ForcedLinearRecurrencePeriodicOrbit
import Mathlib.Analysis.Matrix.Normed

/-!
# Tests for the periodic orbit of a periodically forced linear difference equation

On a two-dimensional instance with zero dynamics and alternating `2`-periodic forcing,
the periodic orbit is computed explicitly from the initial-value formula, a deviating
solution exercises the geometric convergence bound with a nontrivial constant, and an
explicitly given periodic orbit exercises uniqueness.

On a one-dimensional instance with nonzero contracting dynamics (`Υ = (1 / 2) • 1`)
and constant nonzero forcing, the periodic orbit is computed from the initial-value
formula at a nonzero monodromy, a solution deviating at every time exercises the
geometric convergence bound, and a constant solution exercises uniqueness.

On a one-dimensional instance with nonzero time-varying `2`-periodic dynamics (`Υ`
alternating `1` and `1 / 2`) and alternating forcing, the monodromy is a product of
distinct matrices and the initial-value weights are nontrivial; the genuinely
`2`-periodic orbit is computed from the initial-value formula, a deviating solution
exercises the geometric convergence bound, and an explicitly given alternating orbit
exercises uniqueness.

Source: N. Chitnis, D. Hardy and T. Smith, "A periodically-forced mathematical model
for the seasonal dynamics of malaria in mosquitoes", Bulletin of Mathematical Biology
(2012), Section 2, Theorem 2.1 (proved via Cushing's theorem on periodic difference
equations), https://doi.org/10.1007/s11538-011-9710-0.
-/

namespace DomainsTest.Biology.ForcedLinearRecurrencePeriodicOrbit

open WantedExt.Biology.ForcedLinearRecurrencePeriodicOrbitWanted
open scoped Matrix
open scoped Matrix.Norms.Operator
open scoped NNReal ENNReal

/-- Zero dynamics: the recurrence reduces to pure forcing. -/
private def Upsilon : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0

/-- Alternating nonnegative forcing with period two. -/
private def Lambda : ℕ → (Fin 2 → ℝ) :=
  fun t => if t % 2 = 0 then ![1, 0] else ![0, 1]

/-- A solution deviating from the periodic orbit only at time zero. -/
private def devSol (xstar : ℕ → (Fin 2 → ℝ)) : ℕ → (Fin 2 → ℝ) :=
  fun t => if t = 0 then ![5, 5] else xstar t

/-- The explicit alternating orbit. -/
private def explSol : ℕ → (Fin 2 → ℝ) :=
  fun t => if Even t then ![0, 1] else ![1, 0]

example : ∃ xstar : ℕ → (Fin 2 → ℝ), ∃ C r : ℝ,
    IsSolution 2 Upsilon Lambda xstar ∧
    Function.Periodic xstar 2 ∧
    xstar 0 = ![0, 1] ∧ xstar 1 = ![1, 0] ∧ xstar 2 = xstar 0 ∧ xstar 4 = ![0, 1] ∧
    (∀ t i, 0 ≤ xstar t i) ∧
    0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ (5 : ℝ) ≤ C ∧
    ∀ t i, |devSol xstar t i - xstar t i| ≤ C * r ^ t := by
  have hΥ : ∀ t : ℕ, Upsilon (t + 2) = Upsilon t := fun t => rfl
  have hΛ : ∀ t : ℕ, Lambda (t + 2) = Lambda t := by
    intro t
    simp only [Lambda]
    rw [show (t + 2) % 2 = t % 2 by omega]
  have hΥ_nonneg : ∀ (t : ℕ) (i j : Fin 2), 0 ≤ Upsilon t i j := by
    intro t i j
    simp [Upsilon]
  have hΛ_nonneg : ∀ (t : ℕ) (i : Fin 2), 0 ≤ Lambda t i := by
    intro t i
    simp only [Lambda]
    split_ifs with h
    · have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> simp
    · have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> simp
  have hmono : monodromy 2 Upsilon 2 = 0 := by
    have h2 : (2 : ℕ) = 1 + 1 := rfl
    simp only [monodromy, transMat, Upsilon, Nat.sub_zero, h2, zero_mul]
  have hρ : spectralRadius ℂ ((monodromy 2 Upsilon 2).map (algebraMap ℝ ℂ)) < 1 := by
    rw [hmono, Matrix.map_zero _ (map_zero _), spectrum.spectralRadius_zero]
    exact zero_lt_one
  obtain ⟨xstar, hsol, hper, hinit, hconv, hnonneg, huniq⟩ :=
    forced_linear_recurrence_periodic_orbit 2 2 (by decide) Upsilon Lambda hΥ hΛ
      hΥ_nonneg hΛ_nonneg hρ
  have ht22 : transMat 2 Upsilon 2 2 = 1 := by simp [transMat]
  have ht21 : transMat 2 Upsilon 2 1 = 0 := by
    have h21 : (2 : ℕ) - 1 = 0 + 1 := by decide
    simp only [transMat, Upsilon, h21, zero_mul]
  have hx0 : xstar 0 = ![0, 1] := by
    have hsum : (∑ s ∈ Finset.range 2, transMat 2 Upsilon 2 (s + 1) *ᵥ Lambda s) =
        (transMat 2 Upsilon 2 (0 + 1) *ᵥ Lambda 0) +
        (transMat 2 Upsilon 2 (1 + 1) *ᵥ Lambda 1) := by
      have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
      rw [show Finset.range 2 = ({0, 1} : Finset ℕ) by decide]
      rw [Finset.sum_insert h01, Finset.sum_singleton]
    rw [hinit, hmono, sub_zero, inv_one, Matrix.one_mulVec, hsum,
      show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl, ht21, ht22,
      Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
    simp [Lambda]
  have hx1 : xstar 1 = ![1, 0] := by
    have h := hsol 0
    rw [show (0 : ℕ) + 1 = 1 from rfl] at h
    simp only [Upsilon, Matrix.zero_mulVec, zero_add] at h
    rw [h]
    simp [Lambda]
  have hper2 : xstar 2 = xstar 0 := by
    have h := hper 0
    rwa [show (0 : ℕ) + 2 = 2 from rfl] at h
  have hzSol : IsSolution 2 Upsilon Lambda (devSol xstar) := by
    intro t
    have hne : t + 1 ≠ 0 := by omega
    simp only [devSol, ite_eq_right hne]
    rw [hsol t]
    simp only [Upsilon, Matrix.zero_mulVec, zero_add]
  have hz0 : devSol xstar 0 = ![5, 5] := by simp [devSol]
  obtain ⟨C, r, hC0, hr0, hr1, hbound⟩ := hconv (devSol xstar) hzSol
  have h5 : (5 : ℝ) ≤ C := by
    have h := hbound 0 0
    rw [hz0, hx0, pow_zero, mul_one] at h
    simp only [Matrix.cons_val_zero] at h
    norm_num at h
    exact h
  have hySol : IsSolution 2 Upsilon Lambda explSol := by
    intro t
    simp only [explSol, Upsilon, Matrix.zero_mulVec, zero_add, Lambda]
    by_cases ht : Even t
    · have ht2 : t % 2 = 0 := Nat.even_iff.mp ht
      have h1 : ¬ Even (t + 1) := Nat.not_even_iff.mpr (by omega)
      rw [ite_eq_right h1, ite_eq_left ht2]
    · have ht2 : t % 2 = 1 := Nat.not_even_iff.mp ht
      have ht2' : t % 2 ≠ 0 := by omega
      have h1 : Even (t + 1) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_left h1, ite_eq_right ht2']
  have hyPer : Function.Periodic explSol 2 := by
    intro t
    simp only [explSol]
    by_cases ht : Even t
    · have ht2 : t % 2 = 0 := Nat.even_iff.mp ht
      have h1 : Even (t + 2) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_left h1, ite_eq_left ht]
    · have ht2 : t % 2 = 1 := Nat.not_even_iff.mp ht
      have h1 : ¬ Even (t + 2) := Nat.not_even_iff.mpr (by omega)
      rw [ite_eq_right h1, ite_eq_right ht]
  have heq := huniq explSol hySol hyPer
  have hx4 : xstar 4 = ![0, 1] := by
    rw [← heq]
    simp only [explSol]
    have h4 : Even (4 : ℕ) := by decide
    rw [ite_eq_left h4]
  exact ⟨xstar, C, r, hsol, hper, hx0, hx1, hper2, hx4, hnonneg, hC0, hr0, hr1, h5,
    hbound⟩

/-- Constant nonzero contracting dynamics: the `1 × 1` scalar matrix `1 / 2`. -/
private noncomputable def Upsilon1 : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ => (1 / 2 : ℝ) • 1

/-- Constant nonzero forcing. -/
private def Lambda1 : ℕ → (Fin 1 → ℝ) := fun _ => ![1]

/-- A solution deviating from the periodic orbit at every time. -/
private noncomputable def devSol1 : ℕ → (Fin 1 → ℝ) := fun t =>
  Nat.rec (motive := fun _ => Fin 1 → ℝ) ![3]
    (fun t xt => Upsilon1 t *ᵥ xt + Lambda1 t) t

example : ∃ xstar : ℕ → (Fin 1 → ℝ), ∃ C r : ℝ,
    IsSolution 1 Upsilon1 Lambda1 xstar ∧
    Function.Periodic xstar 1 ∧
    xstar 0 = ![2] ∧ (∀ t, xstar t = ![2]) ∧
    monodromy 1 Upsilon1 1 ≠ 0 ∧
    (∀ t i, 0 ≤ xstar t i) ∧
    0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ (1 : ℝ) ≤ C ∧ (1 / 2 : ℝ) ≤ C * r ∧
    (∀ t, devSol1 t 0 - xstar t 0 ≠ 0) ∧
    ∀ t i, |devSol1 t i - xstar t i| ≤ C * r ^ t := by
  have hΥ : ∀ t : ℕ, Upsilon1 (t + 1) = Upsilon1 t := fun t => rfl
  have hΛ : ∀ t : ℕ, Lambda1 (t + 1) = Lambda1 t := fun t => rfl
  have hΥ_nonneg : ∀ (t : ℕ) (i j : Fin 1), 0 ≤ Upsilon1 t i j := by
    intro t i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi
    subst hj
    simp only [Upsilon1, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    norm_num
  have hΛ_nonneg : ∀ (t : ℕ) (i : Fin 1), 0 ≤ Lambda1 t i := by
    intro t i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Lambda1, Matrix.cons_val_zero]
    norm_num
  have hmono : monodromy 1 Upsilon1 1 = (1 / 2 : ℝ) • 1 := by
    have h10 : (1 : ℕ) - 0 = 0 + 1 := by decide
    simp only [monodromy, transMat, Upsilon1, h10]
    change (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1 = (1 / 2 : ℝ) • 1
    exact Matrix.mul_one _
  have hmono_ne : monodromy 1 Upsilon1 1 ≠ 0 := by
    rw [hmono]
    intro hcon
    have hentry := congrFun (congrFun hcon 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at hentry
    norm_num at hentry
  have hρ : spectralRadius ℂ ((monodromy 1 Upsilon1 1).map (algebraMap ℝ ℂ)) < 1 := by
    have hle : spectralRadius ℂ ((monodromy 1 Upsilon1 1).map (algebraMap ℝ ℂ)) ≤
        ‖(monodromy 1 Upsilon1 1).map (algebraMap ℝ ℂ)‖₊ :=
      by
        rw [← eNorm_eq_nnNorm]
        exact spectralRadius_le_eNorm (𝕜 := ℂ) _
    have hnorm : ‖(monodromy 1 Upsilon1 1).map (algebraMap ℝ ℂ)‖₊ ≤ (1 / 2 : ℝ≥0) := by
      rw [hmono, Matrix.linfty_opNNNorm_def]
      refine Finset.sup_le fun i _ => ?_
      rw [Fin.sum_univ_one, Matrix.map_apply, nnNorm_algebraMap']
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have hentry : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = 1 / 2 := by
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [hentry, Real.nnNorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact le_rfl
    have hlt : (‖(monodromy 1 Upsilon1 1).map (algebraMap ℝ ℂ)‖₊ : ℝ≥0∞) < 1 := by
      have hle' : (‖(monodromy 1 Upsilon1 1).map (algebraMap ℝ ℂ)‖₊ : ℝ≥0∞) ≤
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr hnorm
      have h12 : (((1 / 2 : ℝ≥0)) : ℝ≥0∞) < 1 := by
        rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
        norm_num
      exact lt_of_le_of_lt hle' h12
    exact lt_of_le_of_lt hle hlt
  obtain ⟨xstar, hsol, hper, hinit, hconv, hnonneg, huniq⟩ :=
    forced_linear_recurrence_periodic_orbit 1 1 (by decide) Upsilon1 Lambda1 hΥ hΛ
      hΥ_nonneg hΛ_nonneg hρ
  have hsum : (∑ s ∈ Finset.range 1, transMat 1 Upsilon1 1 (s + 1) *ᵥ Lambda1 s) =
      transMat 1 Upsilon1 1 (0 + 1) *ᵥ Lambda1 0 := by
    rw [Finset.sum_range_one]
  have ht11 : transMat 1 Upsilon1 1 1 = 1 := by simp [transMat]
  have hb : (∑ s ∈ Finset.range 1, transMat 1 Upsilon1 1 (s + 1) *ᵥ Lambda1 s) = ![1] := by
    rw [hsum, show (0 : ℕ) + 1 = 1 from rfl, ht11, Matrix.one_mulVec]
    simp [Lambda1]
  have hsmul2 : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![2] = ![1] := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    norm_num
  have hA : (1 - (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (1 / 2 : ℝ) • 1 := by
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : ℝ) • 1 := (one_smul _ _).symm
    nth_rewrite 1 [h1]
    rw [← sub_smul]
    congr 1
    norm_num
  have hdet : IsUnit (1 - (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
    rw [hA, Matrix.det_fin_one]
    have hentry : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = 1 / 2 := by
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hentry]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdet' : IsUnit (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).det := by
    rw [← hA]
    exact hdet
  have htarget : (1 - monodromy 1 Upsilon1 1)⁻¹ *ᵥ
      (∑ s ∈ Finset.range 1, transMat 1 Upsilon1 1 (s + 1) *ᵥ Lambda1 s) = ![2] := by
    rw [hmono, hb, hA]
    have h1 : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ
        (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ ![1]) = ![1] := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet', Matrix.one_mulVec]
    have hinv : (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ *
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 :=
      Matrix.nonsing_inv_mul _ hdet'
    have hcancel : ∀ v : Fin 1 → ℝ,
        (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ *ᵥ
          (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v) = v := by
      intro v
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have h4 : (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ *ᵥ
        (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ
          ((((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ *ᵥ ![1])) =
        (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ *ᵥ
          (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![2]) := by
      rw [h1, hsmul2]
    rw [hcancel, hcancel] at h4
    exact h4
  have hx0 : xstar 0 = ![2] := hinit.trans htarget
  have hadd : (![1] : Fin 1 → ℝ) + ![1] = ![2] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Pi.add_apply, Matrix.cons_val_zero]
    norm_num
  have hconst_sol : IsSolution 1 Upsilon1 Lambda1 (fun _ => ![2]) := by
    intro t
    change (![2] : Fin 1 → ℝ) = Upsilon1 t *ᵥ ![2] + Lambda1 t
    have h2t : Upsilon1 t *ᵥ ![2] = ![1] := hsmul2
    rw [h2t]
    exact hadd.symm
  have hconst_per : Function.Periodic (fun _ : ℕ => (![2] : Fin 1 → ℝ)) 1 :=
    fun t => rfl
  have heq := huniq _ hconst_sol hconst_per
  have hxstar_t : ∀ t, xstar t = ![2] := fun t => (congrFun heq t).symm
  have hdev_sol : IsSolution 1 Upsilon1 Lambda1 devSol1 := fun t => rfl
  have hdev : ∀ t, devSol1 t 0 = 2 + (1 / 2) ^ t := by
    intro t
    induction t with
    | zero =>
      have h0 : devSol1 0 = ![3] := rfl
      rw [h0]
      simp only [Matrix.cons_val_zero, pow_zero]
      norm_num
    | succ t IH =>
      have hstep : devSol1 (t + 1) = Upsilon1 t *ᵥ devSol1 t + Lambda1 t := rfl
      have hmv : (Upsilon1 t *ᵥ devSol1 t) 0 = (1 / 2) * devSol1 t 0 := by
        have hU : Upsilon1 t = (1 / 2 : ℝ) • 1 := rfl
        rw [hU, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      have hLam : Lambda1 t 0 = 1 := by simp [Lambda1]
      rw [hstep, Pi.add_apply, hmv, IH, hLam, pow_succ]
      ring
  obtain ⟨C, r, hC0, hr0, hr1, hbound⟩ := hconv devSol1 hdev_sol
  have hC1 : (1 : ℝ) ≤ C := by
    have h := hbound 0 0
    rw [hdev 0, hx0] at h
    simp only [Matrix.cons_val_zero, pow_zero, mul_one] at h
    norm_num at h
    exact h
  have hCr : (1 / 2 : ℝ) ≤ C * r := by
    have h := hbound 1 0
    rw [hdev 1, hxstar_t 1] at h
    simp only [Matrix.cons_val_zero, pow_one] at h
    norm_num at h
    exact h
  have hdev_ne : ∀ t, devSol1 t 0 - xstar t 0 ≠ 0 := by
    intro t
    rw [hdev t, hxstar_t t]
    simp only [Matrix.cons_val_zero]
    have hpos : (0 : ℝ) < (1 / 2) ^ t := by positivity
    have hsub : (2 : ℝ) + (1 / 2) ^ t - 2 = (1 / 2) ^ t := by ring
    rw [hsub]
    exact ne_of_gt hpos
  exact ⟨xstar, C, r, hsol, hper, hx0, hxstar_t, hmono_ne, hnonneg, hC0, hr0, hr1, hC1,
    hCr, hdev_ne, hbound⟩

/-- Time-varying contracting dynamics alternating `1` and `1 / 2` with period two. -/
private noncomputable def Upsilon2 : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
  fun t => if t % 2 = 0 then 1 else (1 / 2 : ℝ) • 1

/-- Alternating nonnegative forcing with period two. -/
private def Lambda2 : ℕ → (Fin 1 → ℝ) :=
  fun t => if t % 2 = 0 then ![1] else ![0]

/-- A solution deviating from the periodic orbit, started from `![3]`. -/
private noncomputable def devSol2 : ℕ → (Fin 1 → ℝ) := fun t =>
  Nat.rec (motive := fun _ => Fin 1 → ℝ) ![3]
    (fun t xt => Upsilon2 t *ᵥ xt + Lambda2 t) t

/-- The explicit alternating orbit. -/
private def explSol2 : ℕ → (Fin 1 → ℝ) :=
  fun t => if t % 2 = 0 then ![1] else ![2]

example : ∃ xstar : ℕ → (Fin 1 → ℝ), ∃ C r : ℝ,
    IsSolution 1 Upsilon2 Lambda2 xstar ∧
    Function.Periodic xstar 2 ∧
    monodromy 1 Upsilon2 2 = (1 / 2 : ℝ) • 1 ∧
    transMat 1 Upsilon2 2 1 = (1 / 2 : ℝ) • 1 ∧
    xstar 0 = ![1] ∧ xstar 1 = ![2] ∧ xstar 1 ≠ xstar 0 ∧
    xstar 2 = xstar 0 ∧ xstar 4 = ![1] ∧
    (∀ t i, 0 ≤ xstar t i) ∧
    0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ (2 : ℝ) ≤ C ∧ (2 : ℝ) ≤ C * r ∧
    ∀ t i, |devSol2 t i - xstar t i| ≤ C * r ^ t := by
  have hΥ : ∀ t : ℕ, Upsilon2 (t + 2) = Upsilon2 t := by
    intro t
    simp only [Upsilon2]
    rw [show (t + 2) % 2 = t % 2 by omega]
  have hΛ : ∀ t : ℕ, Lambda2 (t + 2) = Lambda2 t := by
    intro t
    simp only [Lambda2]
    rw [show (t + 2) % 2 = t % 2 by omega]
  have hU0 : Upsilon2 0 = 1 := by simp [Upsilon2]
  have hU1 : Upsilon2 1 = (1 / 2 : ℝ) • 1 := by simp [Upsilon2]
  have hL0 : Lambda2 0 = ![1] := by simp [Lambda2]
  have hL1 : Lambda2 1 = ![0] := by simp [Lambda2]
  have hΥ_nonneg : ∀ (t : ℕ) (i j : Fin 1), 0 ≤ Upsilon2 t i j := by
    intro t i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi
    subst hj
    simp only [Upsilon2]
    split_ifs with h
    · simp only [Matrix.one_apply_eq]
      norm_num
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      norm_num
  have hΛ_nonneg : ∀ (t : ℕ) (i : Fin 1), 0 ≤ Lambda2 t i := by
    intro t i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Lambda2]
    split_ifs with h
    · simp only [Matrix.cons_val_zero]
      norm_num
    · simp only [Matrix.cons_val_zero]
      norm_num
  have ht22 : transMat 1 Upsilon2 2 2 = 1 := by simp [transMat]
  have ht21 : transMat 1 Upsilon2 2 1 = (1 / 2 : ℝ) • 1 := by
    have h21 : (2 : ℕ) - 1 = 0 + 1 := by decide
    simp only [transMat, h21]
    change Upsilon2 (1 + 0) * 1 = (1 / 2 : ℝ) • 1
    rw [show (1 : ℕ) + 0 = 1 from rfl, hU1, Matrix.mul_one]
  have hmono : monodromy 1 Upsilon2 2 = (1 / 2 : ℝ) • 1 := by
    have h20 : (2 : ℕ) - 0 = 1 + 1 := by decide
    simp only [monodromy, transMat, h20]
    change Upsilon2 (0 + 1) * (Upsilon2 (0 + 0) * 1) = (1 / 2 : ℝ) • 1
    rw [show (0 : ℕ) + 1 = 1 from rfl, show (0 : ℕ) + 0 = 0 from rfl, hU0, hU1,
      Matrix.mul_one, Matrix.mul_one]
  have hρ : spectralRadius ℂ ((monodromy 1 Upsilon2 2).map (algebraMap ℝ ℂ)) < 1 := by
    have hle : spectralRadius ℂ ((monodromy 1 Upsilon2 2).map (algebraMap ℝ ℂ)) ≤
        ‖(monodromy 1 Upsilon2 2).map (algebraMap ℝ ℂ)‖₊ :=
      by
        rw [← eNorm_eq_nnNorm]
        exact spectralRadius_le_eNorm (𝕜 := ℂ) _
    have hnorm : ‖(monodromy 1 Upsilon2 2).map (algebraMap ℝ ℂ)‖₊ ≤ (1 / 2 : ℝ≥0) := by
      rw [hmono, Matrix.linfty_opNNNorm_def]
      refine Finset.sup_le fun i _ => ?_
      rw [Fin.sum_univ_one, Matrix.map_apply, nnNorm_algebraMap']
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have hentry : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = 1 / 2 := by
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [hentry, Real.nnNorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact le_rfl
    have hlt : (‖(monodromy 1 Upsilon2 2).map (algebraMap ℝ ℂ)‖₊ : ℝ≥0∞) < 1 := by
      have hle' : (‖(monodromy 1 Upsilon2 2).map (algebraMap ℝ ℂ)‖₊ : ℝ≥0∞) ≤
          ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr hnorm
      have h12 : (((1 / 2 : ℝ≥0)) : ℝ≥0∞) < 1 := by
        rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
        norm_num
      exact lt_of_le_of_lt hle' h12
    exact lt_of_le_of_lt hle hlt
  obtain ⟨xstar, hsol, hper, hinit, hconv, hnonneg, huniq⟩ :=
    forced_linear_recurrence_periodic_orbit 1 2 (by decide) Upsilon2 Lambda2 hΥ hΛ
      hΥ_nonneg hΛ_nonneg hρ
  have hsum : (∑ s ∈ Finset.range 2, transMat 1 Upsilon2 2 (s + 1) *ᵥ Lambda2 s) =
      (transMat 1 Upsilon2 2 (0 + 1) *ᵥ Lambda2 0) +
      (transMat 1 Upsilon2 2 (1 + 1) *ᵥ Lambda2 1) := by
    have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
    rw [show Finset.range 2 = ({0, 1} : Finset ℕ) by decide]
    rw [Finset.sum_insert h01, Finset.sum_singleton]
  have hMv1 : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![1] = ![1 / 2] := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    norm_num
  have hhalf0 : (![1 / 2] : Fin 1 → ℝ) + ![0] = ![1 / 2] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Pi.add_apply, Matrix.cons_val_zero]
    norm_num
  have hb : (∑ s ∈ Finset.range 2, transMat 1 Upsilon2 2 (s + 1) *ᵥ Lambda2 s) =
      ![1 / 2] := by
    rw [hsum, show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl,
      ht21, ht22, hL0, hL1, Matrix.one_mulVec, hMv1, hhalf0]
  have hA : (1 - (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (1 / 2 : ℝ) • 1 := by
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : ℝ) • 1 := (one_smul _ _).symm
    nth_rewrite 1 [h1]
    rw [← sub_smul]
    congr 1
    norm_num
  have hdet : IsUnit (1 - (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
    rw [hA, Matrix.det_fin_one]
    have hentry : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = 1 / 2 := by
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hentry]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdet' : IsUnit (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).det := by
    rw [← hA]
    exact hdet
  have hcancel : ∀ v : Fin 1 → ℝ,
      (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))⁻¹ *ᵥ
        (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet', Matrix.one_mulVec]
  have htarget : (1 - monodromy 1 Upsilon2 2)⁻¹ *ᵥ
      (∑ s ∈ Finset.range 2, transMat 1 Upsilon2 2 (s + 1) *ᵥ Lambda2 s) = ![1] := by
    rw [hmono, hA, hb, ← hMv1]
    exact hcancel ![1]
  have hx0 : xstar 0 = ![1] := hinit.trans htarget
  have hadd : (![1] : Fin 1 → ℝ) + ![1] = ![2] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Pi.add_apply, Matrix.cons_val_zero]
    norm_num
  have hx1 : xstar 1 = ![2] := by
    have h := hsol 0
    rw [show (0 : ℕ) + 1 = 1 from rfl, hx0, hU0, hL0, Matrix.one_mulVec] at h
    rw [h, hadd]
  have hne : xstar 1 ≠ xstar 0 := by
    rw [hx1, hx0]
    intro hcon
    have hentry := congrFun hcon 0
    simp only [Matrix.cons_val_zero] at hentry
    norm_num at hentry
  have hper2 : xstar 2 = xstar 0 := by
    have h := hper 0
    rwa [show (0 : ℕ) + 2 = 2 from rfl] at h
  have hsmul2 : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![2] = ![1] := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    norm_num
  have h10 : (![1] : Fin 1 → ℝ) + ![0] = ![1] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Pi.add_apply, Matrix.cons_val_zero]
    norm_num
  have hexp_sol : IsSolution 1 Upsilon2 Lambda2 explSol2 := by
    intro t
    simp only [explSol2, Upsilon2, Lambda2]
    by_cases ht : t % 2 = 0
    · have h1 : (t + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, ite_eq_right h1,
        Matrix.one_mulVec, hadd]
    · have h1 : (t + 1) % 2 = 0 := by omega
      rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, ite_eq_left h1,
        hsmul2, h10]
  have hexp_per : Function.Periodic explSol2 2 := by
    intro t
    simp only [explSol2]
    rw [show (t + 2) % 2 = t % 2 by omega]
  have heq := huniq explSol2 hexp_sol hexp_per
  have hx4 : xstar 4 = ![1] := by
    rw [← heq]
    simp [explSol2]
  have hdev_sol : IsSolution 1 Upsilon2 Lambda2 devSol2 := fun t => rfl
  have hdev1 : devSol2 1 = ![4] := by
    have hstep : devSol2 (0 + 1) = Upsilon2 0 *ᵥ devSol2 0 + Lambda2 0 := rfl
    have h0 : devSol2 0 = ![3] := rfl
    have hadd31 : (![3] : Fin 1 → ℝ) + ![1] = ![4] := by
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [Pi.add_apply, Matrix.cons_val_zero]
      norm_num
    rw [show (0 : ℕ) + 1 = 1 from rfl, h0, hU0, hL0, Matrix.one_mulVec,
      hadd31] at hstep
    exact hstep
  obtain ⟨C, r, hC0, hr0, hr1, hbound⟩ := hconv devSol2 hdev_sol
  have hC2 : (2 : ℝ) ≤ C := by
    have h := hbound 0 0
    have h0 : devSol2 0 = ![3] := rfl
    rw [h0, hx0, pow_zero, mul_one] at h
    simp only [Matrix.cons_val_zero] at h
    norm_num at h
    exact h
  have hCr : (2 : ℝ) ≤ C * r := by
    have h := hbound 1 0
    rw [hdev1, hx1, pow_one] at h
    simp only [Matrix.cons_val_zero] at h
    norm_num at h
    exact h
  exact ⟨xstar, C, r, hsol, hper, hmono, ht21, hx0, hx1, hne, hper2, hx4, hnonneg,
    hC0, hr0, hr1, hC2, hCr, hbound⟩

end DomainsTest.Biology.ForcedLinearRecurrencePeriodicOrbit
