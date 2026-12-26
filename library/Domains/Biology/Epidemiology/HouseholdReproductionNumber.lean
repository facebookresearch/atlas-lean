/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Complex.Module
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expected case counts with no global transmission

With zero mean global transmission, the household matrix shifts the vector of past household
counts without creating new households. For household-model weights, the expected global count
in generation `n` equals the initial household's expected count in generation `n` for `n < n_H`
and is zero thereafter. In particular, if `n_H ≥ 1`, `μ_0 = 1`, and `μ_i ≥ 0` for every `i`, the
`n`th roots of the expected case counts tend to 0.

When `n_H ≥ 1`, `μ_G > 0`, `μ_0 = 1` and all `μ_i ≥ 0`, the characteristic equation (3.3)
has one positive root. It equals the spectral radius of the household matrix, even if trailing
weights vanish. To bound the spectrum, use the scalar equation from the left eigenvector
recurrence and apply the triangle inequality.

## References

* Lorenzo Pellis, Frank Ball and Pieter Trapman, *Reproduction numbers for epidemic models with
  households and other social structures. I. Definition and calculation of R₀*, Mathematical
  Biosciences 235 (2012), no. 1, pp. 85–97. The zero-transmission result follows from Eq. (3.2)
  and the recurrences in Section 3.2.3 (Lemmas 1–2, in particular Eqs. (3.13)–(3.14)), without
  the positive regularity used in the proof of Theorem 1. The root characterization is
  Corollary 1, Eq. (3.3). https://doi.org/10.1016/j.mbs.2011.10.009
-/

open Filter Topology

namespace WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted

variable {nH : ℕ}

@[expose] public section

/-- The matrix `A_{n_H}` of Pellis, Ball and Trapman (2012, Eq. (3.2)): its first column is
`(μ_G μ_0, …, μ_G μ_{n_H-1})`, it has ones on the superdiagonal, and zeros elsewhere. -/
def householdMatrix (μG : ℝ) (μ : Fin nH → ℝ) : Matrix (Fin nH) (Fin nH) ℝ :=
  fun i j => (if (j : ℕ) = 0 then μG * μ i else 0) + (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)

/-- The expected number `x_n = ∑_i μ_i u_{n-i}` of cases in global generation `n`, where
`(u_n, …, u_{n-n_H+1}) = e₀ A^n` are the expected numbers of households infected in the last
`n_H` global generations (Lemmas 1–2). -/
noncomputable def expectedCases (μG : ℝ) (μ : Fin nH → ℝ) (n : ℕ) : ℝ :=
  ∑ i, μ i * (Matrix.vecMul (Pi.single ⟨0, Fin.pos i⟩ 1) (householdMatrix μG μ ^ n) i)

end

/- The first column and superdiagonal specify the household matrix entrywise. -/
public theorem householdMatrix_apply (μG : ℝ) (μ : Fin nH → ℝ) (i j : Fin nH) :
    householdMatrix μG μ i j = (if (j : ℕ) = 0 then μG * μ i else 0) +
      (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) :=
  rfl

private lemma householdMatrix_zero_pow_apply (μ : Fin nH → ℝ) (n : ℕ) (i j : Fin nH) :
    (householdMatrix 0 μ ^ n) i j = if j.val = i.val + n then 1 else 0 := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : j.val = i.val + (n + 1)
    · have hk : i.val + n < nH := by omega
      let k : Fin nH := ⟨i.val + n, hk⟩
      rw [ite_eq_left h, Finset.sum_eq_single k]
      · simp [ih, k, householdMatrix, h, Nat.add_assoc]
      · intro l _ hl
        have hl' : l.val ≠ i.val + n := fun he => hl (Fin.ext he)
        simp [ih, hl']
      · simp
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.val = i.val + n
      · have hkj : j.val ≠ k.val + 1 := by omega
        simp [householdMatrix, hkj]
      · simp [ih, hk]

/-- **Case counts without global transmission.** For any real weights `μ`, `expectedCases 0 μ n`
equals `μ ⟨n, h⟩` when `h : n < nH`, and is zero when `nH ≤ n`. -/
public theorem expectedCases_zero (μ : Fin nH → ℝ) (n : ℕ) :
    expectedCases 0 μ n = if h : n < nH then μ ⟨n, h⟩ else 0 := by
  simp only [expectedCases, Matrix.single_one_vecMul, Matrix.row_apply,
    householdMatrix_zero_pow_apply, zero_add, mul_ite, mul_one, mul_zero]
  by_cases h : n < nH
  · rw [dite_eq_left h]
    let i : Fin nH := ⟨n, h⟩
    have hi (j : Fin nH) : j.val = n ↔ j = i := by
      change j.val = i.val ↔ j = i
      exact Fin.ext_iff.symm
    simp only [hi, Fintype.sum_ite_eq', i]
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hi : i.val = n => h (hi ▸ i.isLt))

/-- **No global transmission** (Pellis, Ball and Trapman 2012, Section 3, the case `μ_G = 0`
of Theorem 1). Let `n_H ≥ 1`, `μ_0 = 1` and `μ_i ≥ 0` for all `i`. If `μ_G = 0`, then
`x_n^(1/n) → 0`, so the household `R₀` is `0`.

Source: Pellis, Ball and Trapman (2012), Theorem 1. -/
public theorem tendsto_expectedCases_rpow_of_zero (hnH : 0 < nH) (μ : Fin nH → ℝ)
    (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    Tendsto (fun n : ℕ => expectedCases 0 μ n ^ ((1 : ℝ) / n)) atTop (𝓝 0) := by
  -- These assumptions describe the model; the finite support does not need them.
  have _ := hμ0
  have _ := hμ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop nH] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hnH.trans_le hn))
  rw [expectedCases_zero, dite_eq_right (not_lt_of_ge hn), Real.zero_rpow (one_div_ne_zero hn0)]

end WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted

namespace Domains.Biology.Epidemiology.HouseholdReproductionNumber

@[expose] public section

open Finset Matrix
open WantedExt.Biology.Epidemiology.HouseholdReproductionNumberWanted

variable {nH : ℕ}

/-- The spectral radius of `A_{n_H}`, as a real number. -/
noncomputable def spectralRadiusReal (A : Matrix (Fin nH) (Fin nH) ℝ) : ℝ :=
  (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal

/- The real-valued radius is computed from the complexification of the matrix. -/
theorem spectralRadiusReal_eq_toReal (A : Matrix (Fin nH) (Fin nH) ℝ) :
    spectralRadiusReal A = (spectralRadius ℂ (A.map (algebraMap ℝ ℂ))).toReal :=
  rfl

open scoped Matrix

private theorem vecMul_householdMatrix_map (μG : ℝ) (μ : Fin nH → ℝ)
    (v : Fin nH → ℂ) :
    ∀ j : Fin nH, (v ᵥ* (householdMatrix μG μ).map (algebraMap ℝ ℂ)) j =
      if _hj : j.val = 0 then ∑ i, v i * (algebraMap ℝ ℂ (μG * μ i))
      else v ⟨j.val - 1, by omega⟩ := by
  intro j
  by_cases hj : j.val = 0
  · rw [dite_eq_left hj, Matrix.vecMul, dotProduct]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.map_apply, householdMatrix_apply, hj]
  · rw [dite_eq_right hj, Matrix.vecMul, dotProduct]
    let k : Fin nH := ⟨j.val - 1, by omega⟩
    have hk (i : Fin nH) : j.val = i.val + 1 ↔ i = k := by
      rw [Fin.ext_iff]
      change j.val = i.val + 1 ↔ i.val = j.val - 1
      omega
    simp only [Matrix.map_apply, householdMatrix_apply, hj, ite_false, zero_add, hk,
      apply_ite (algebraMap ℝ ℂ), map_one, map_zero, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq']
    rfl

private theorem mem_spectrum_iff_household_sum (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (z : ℂ) (hz : z ≠ 0) :
    z ∈ spectrum ℂ ((householdMatrix μG μ).map (algebraMap ℝ ℂ)) ↔
      ∑ i, (algebraMap ℝ ℂ (μG * μ i)) / z ^ ((i : ℕ) + 1) = 1 := by
  let A := (householdMatrix μG μ).map (algebraMap ℝ ℂ)
  let zeroIndex : Fin nH := ⟨0, hnH⟩
  have hm (v : Fin nH → ℂ) : v ᵥ* (algebraMap ℂ _ z - A) = z • v - v ᵥ* A := by
    rw [Matrix.vecMul_sub, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [spectrum.mem_iff, ← Matrix.vecMul_injective_iff_isUnit, Function.not_injective_iff]
  constructor
  · rintro ⟨a, b, hab, hne⟩
    let v := a - b
    have hv : v ≠ 0 := sub_ne_zero.mpr hne
    have he : v ᵥ* A = z • v := by
      have hv' : v ᵥ* (algebraMap ℂ _ z - A) = 0 := by
        rw [show v = a - b from rfl, Matrix.sub_vecMul, hab, sub_self]
      exact (sub_eq_zero.mp (by rwa [hm] at hv')).symm
    have hcoord (k : ℕ) (hk : k < nH) : v ⟨k, hk⟩ = v zeroIndex / z ^ k := by
      induction k with
      | zero => simp [zeroIndex]
      | succ k ih =>
        have h := congrFun he (⟨k + 1, hk⟩ : Fin nH)
        rw [vecMul_householdMatrix_map, dite_eq_right (Nat.succ_ne_zero k)] at h
        change v ⟨k, by omega⟩ = z * v ⟨k + 1, hk⟩ at h
        rw [ih (by omega)] at h
        rw [pow_succ z k, ← div_div, eq_div_iff hz]
        simpa only [mul_comm] using h.symm
    have hv0 : v zeroIndex ≠ 0 := by
      intro h
      exact hv (funext fun i ↦ by rw [hcoord i.val i.isLt, h, zero_div]; rfl)
    have h0 := congrFun he zeroIndex
    rw [vecMul_householdMatrix_map, dite_eq_left (show zeroIndex.val = 0 from rfl)] at h0
    change (∑ i, v i * algebraMap ℝ ℂ (μG * μ i)) = z * v zeroIndex at h0
    have hh : z * v zeroIndex * (∑ i, algebraMap ℝ ℂ (μG * μ i) / z ^ (i.val + 1)) =
        z * v zeroIndex * 1 := by
      calc
        _ = ∑ i, v i * algebraMap ℝ ℂ (μG * μ i) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [hcoord i.val i.isLt, pow_succ]
          field_simp
        _ = _ := h0.trans (mul_one _).symm
    exact mul_left_cancel₀ (mul_ne_zero hz hv0) hh
  · intro h
    let v (i : Fin nH) := 1 / z ^ i.val
    have hv : v ≠ 0 := by
      intro hv
      have := congrFun hv zeroIndex
      simp [v, zeroIndex] at this
    have he : v ᵥ* A = z • v := by
      funext j
      rw [vecMul_householdMatrix_map]
      by_cases hj : j.val = 0
      · rw [dite_eq_left hj]
        change (∑ i, (1 / z ^ i.val) * algebraMap ℝ ℂ (μG * μ i)) = z * (1 / z ^ j.val)
        calc
          _ = z * (∑ i, algebraMap ℝ ℂ (μG * μ i) / z ^ (i.val + 1)) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro i _
            rw [pow_succ]
            field_simp
          _ = _ := by rw [h, hj, pow_zero, div_one]
      · rw [dite_eq_right hj]
        change 1 / z ^ (j.val - 1) = z * (1 / z ^ j.val)
        conv_rhs => rw [show j.val = j.val - 1 + 1 by omega, pow_succ]
        field_simp
    exact ⟨v, 0, by rw [hm, he, sub_self, Matrix.zero_vecMul], hv⟩

private theorem household_spectralRadius_of_root (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (h₀ : 0 ≤ μG) (hμ : ∀ i, 0 ≤ μ i) (lam : ℝ) (hlam : 0 < lam)
    (hroot : ∑ i, μG * μ i / lam ^ ((i : ℕ) + 1) = 1) :
    spectralRadiusReal (householdMatrix μG μ) = lam := by
  let A := (householdMatrix μG μ).map (algebraMap ℝ ℂ)
  have hmem : (lam : ℂ) ∈ spectrum ℂ A := by
    apply (mem_spectrum_iff_household_sum hnH μG μ _ (by exact_mod_cast hlam.ne')).2
    have h := congrArg (algebraMap ℝ ℂ) hroot
    change ∑ i, (algebraMap ℝ ℂ (μG * μ i)) / (algebraMap ℝ ℂ lam) ^ (i.val + 1) = 1
    simpa only [map_sum, map_div₀, map_pow, map_one] using h
  have hbound (z : ℂ) (hz : z ∈ spectrum ℂ A) : ‖z‖ ≤ lam := by
    by_contra! hlt
    have hz0 : z ≠ 0 := by
      intro he
      rw [he, norm_zero] at hlt
      exact (hlt.not_gt hlam)
    have hsum := (mem_spectrum_iff_household_sum hnH μG μ z hz0).1 hz
    have habs : 1 ≤ ∑ i, μG * μ i / ‖z‖ ^ ((i : ℕ) + 1) := by
      have hh := norm_sum_le (univ : Finset (Fin nH))
        (fun i ↦ algebraMap ℝ ℂ (μG * μ i) / z ^ (i.val + 1))
      rw [hsum, norm_one] at hh
      have hnorm (i : Fin nH) : ‖algebraMap ℝ ℂ (μG * μ i)‖ = μG * μ i := by
        change ‖((μG * μ i : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h₀ (hμ i))]
      simpa only [norm_div, norm_pow, hnorm] using hh
    have hcmp : (∑ i, μG * μ i / ‖z‖ ^ ((i : ℕ) + 1)) ≤
        lam / ‖z‖ * ∑ i, μG * μ i / lam ^ ((i : ℕ) + 1) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have hz' := hlam.trans hlt
      have hp := pow_le_pow_left₀ hlam.le hlt.le i.val
      rw [pow_succ ‖z‖, pow_succ lam]
      field_simp
      nlinarith [mul_nonneg (mul_nonneg h₀ (hμ i)) (sub_nonneg.mpr hp)]
    rw [hroot, mul_one] at hcmp
    exact (not_le_of_gt (div_lt_one (hlam.trans hlt) |>.mpr hlt)) (habs.trans hcmp)
  have hradius : spectralRadius ℂ A = ENNReal.ofReal lam := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
    · rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hbound z hz)
    · have hm := le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ A) ↦ ‖z‖ₑ)
        (lam : ℂ) hmem
      rwa [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg hlam.le] at hm
  rw [spectralRadiusReal_eq_toReal]
  change (spectralRadius ℂ A).toReal = lam
  rw [hradius, ENNReal.toReal_ofReal hlam.le]

/-- **`R₀` as the root of the characteristic equation** (Pellis, Ball and Trapman 2012,
Corollary 1). Let `n_H ≥ 1`, `μ_G > 0`, `μ_0 = 1` and `μ_i ≥ 0` for all `i`. Then
`∑_{i < n_H} μ_G μ_i / λ^(i+1) = 1` has exactly one positive solution `λ`, and every positive
solution equals the spectral radius `ρ(A_{n_H})`.

Source: Pellis, Ball and Trapman (2012), Corollary 1, Eq. (3.3). -/
theorem existsUnique_root_eq_spectralRadius (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    (∃! lam : ℝ, 0 < lam ∧ ∑ i, μG * μ i / lam ^ ((i : ℕ) + 1) = 1) ∧
      ∀ lam : ℝ, 0 < lam → ∑ i, μG * μ i / lam ^ ((i : ℕ) + 1) = 1 →
        lam = spectralRadiusReal (householdMatrix μG μ) := by
  refine ⟨?_, fun lam hlam hroot ↦ (household_spectralRadius_of_root hnH μG μ hμG.le hμ
    lam hlam hroot).symm⟩
  let c (i : Fin nH) := μG * μ i
  let zeroIndex : Fin nH := ⟨0, hnH⟩
  let F (s : ℝ) := ∑ i, c i / s ^ ((i : ℕ) + 1)
  have hc (i : Fin nH) : 0 ≤ c i := mul_nonneg hμG.le (hμ i)
  have h0 : c zeroIndex = μG := by simp [c, zeroIndex, hμ0]
  have hsum : μG ≤ ∑ i, c i := h0 ▸ single_le_sum (fun i _ ↦ hc i) (mem_univ zeroIndex)
  let a := μG / 2
  let b := max 1 (2 * ∑ i, c i)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 1 ≤ b := le_max_left _ _
  have hab : a ≤ b := by dsimp [a]; linarith [le_max_right 1 (2 * ∑ i, c i)]
  have hlo : 1 ≤ F a := by
    have h := single_le_sum (f := fun i ↦ c i / a ^ ((i : ℕ) + 1))
      (fun i _ ↦ div_nonneg (hc i) (pow_nonneg ha.le _)) (mem_univ zeroIndex)
    simp only [h0, zeroIndex, zero_add, pow_one] at h
    have he : μG / a = 2 := by dsimp [a]; field_simp
    rw [he] at h
    exact one_le_two.trans h
  have hhi : F b ≤ 1 := by
    calc
      F b ≤ ∑ i, c i / b := sum_le_sum fun i _ ↦
        div_le_div_of_nonneg_left (hc i) (zero_lt_one.trans_le hb)
          (by simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ i.val + 1 by omega))
      _ = (∑ i, c i) / b := (sum_div _ _ _).symm
      _ ≤ 1 := (div_le_one (zero_lt_one.trans_le hb)).mpr (by
        linarith [le_max_right 1 (2 * ∑ i, c i)])
  have hterm (i : Fin nH) : ContinuousOn (fun s ↦ c i / s ^ (i.val + 1)) (Set.Icc a b) :=
    continuousOn_const.div (continuous_id.pow _).continuousOn
      (fun s hs ↦ pow_ne_zero _ (ha.trans_le hs.1).ne')
  have hcont : ContinuousOn F (Set.Icc a b) := by
    dsimp only [F]
    induction (univ : Finset (Fin nH)) using Finset.induction_on with
    | empty => simpa only [sum_empty] using continuousOn_const
    | @insert i s hi ih =>
      apply ((hterm i).add ih).congr
      intro x _
      dsimp only [Pi.add_apply]
      exact sum_insert hi
  obtain ⟨root, hr, heq⟩ := intermediate_value_Icc' hab hcont ⟨hhi, hlo⟩
  have hroot : 0 < root := ha.trans_le hr.1
  have hanti : StrictAntiOn F (Set.Ioi 0) := by
    intro x hx y hy hxy
    apply sum_lt_sum
    · intro i _
      exact div_le_div_of_nonneg_left (hc i) (pow_pos hx _)
        (pow_le_pow_left₀ hx.le hxy.le _)
    · refine ⟨zeroIndex, mem_univ _, ?_⟩
      simp only [h0, zeroIndex, zero_add, pow_one]
      exact div_lt_div_of_pos_left hμG hx hxy
  refine ⟨root, ⟨hroot, heq⟩, fun s hs ↦ ?_⟩
  exact hanti.injOn hs.1 hroot (hs.2.trans heq.symm)

open MeasureTheory ProbabilityTheory MathlibExt.Probability

/-- The household reproduction number `R* = μ_G ∑_i μ_i`: the mean number of households
infected by the cases of one household. -/
def householdR (μG : ℝ) (μ : Fin nH → ℝ) : ℝ :=
  μG * ∑ i, μ i

private theorem vecMul_householdMatrix_real (μG : ℝ) (μ : Fin nH → ℝ) (v : Fin nH → ℝ) :
    ∀ j : Fin nH, (v ᵥ* householdMatrix μG μ) j =
      if _hj : j.val = 0 then ∑ i, v i * (μG * μ i)
      else v ⟨j.val - 1, by omega⟩ := by
  intro j
  by_cases hj : j.val = 0
  · rw [dite_eq_left hj, Matrix.vecMul, dotProduct]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [householdMatrix_apply, hj]
  · rw [dite_eq_right hj, Matrix.vecMul, dotProduct]
    let k : Fin nH := ⟨j.val - 1, by omega⟩
    have hk (i : Fin nH) : j.val = i.val + 1 ↔ i = k := by
      rw [Fin.ext_iff]
      change j.val = i.val + 1 ↔ i.val = j.val - 1
      omega
    simp only [householdMatrix_apply, hj, ite_false, zero_add, hk, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq']
    rfl

private theorem tendsto_const_mul_pow_rpow {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ => (a * lam ^ n) ^ ((1 : ℝ) / n)) atTop (𝓝 lam) := by
  have h1 : Tendsto (fun n : ℕ => a ^ ((1 : ℝ) / n) * lam) atTop (𝓝 (a ^ (0 : ℝ) * lam)) := by
    refine ((Real.continuousAt_const_rpow ha.ne').tendsto.comp ?_).mul tendsto_const_nhds
    exact tendsto_one_div_atTop_nhds_zero_nat
  rw [Real.rpow_zero, one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.mul_rpow ha.le (pow_nonneg hlam.le n), ← Real.rpow_natCast lam n,
    ← Real.rpow_mul hlam.le, mul_one_div_cancel hn0, Real.rpow_one]

/-- **The household `R₀` is the dominant eigenvalue** (Pellis, Ball and Trapman 2012,
Theorem 1, with Lemmas 1–3). Let `n_H ≥ 1`, `μ_G > 0`, `μ_0 = 1` and `μ_i ≥ 0` for all `i`.
Then the per-generation growth of the expected numbers of cases exists and equals the spectral
radius of `A_{n_H}`: `x_n^(1/n) → ρ(A_{n_H})` as `n → ∞`.

Source: Pellis, Ball and Trapman (2012), Theorem 1. -/
theorem tendsto_expectedCases_rpow (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    Tendsto (fun n : ℕ => expectedCases μG μ n ^ ((1 : ℝ) / n)) atTop
      (𝓝 (spectralRadiusReal (householdMatrix μG μ))) := by
  obtain ⟨⟨lam, ⟨hlam, hroot⟩, _⟩, hlam_eq⟩ :=
    existsUnique_root_eq_spectralRadius hnH μG μ hμG hμ0 hμ
  rw [← hlam_eq lam hlam hroot]
  let A := householdMatrix μG μ
  let zeroIndex : Fin nH := ⟨0, hnH⟩
  let u (n : ℕ) : Fin nH → ℝ := Pi.single zeroIndex (1 : ℝ) ᵥ* A ^ n
  let w (i : Fin nH) : ℝ := μG * μ i / lam ^ ((i : ℕ) + 1)
  let v (n : ℕ) (j : Fin nH) : ℝ := u n j * lam ^ (j : ℕ) / lam ^ n
  have hw_nonneg (i : Fin nH) : 0 ≤ w i :=
    div_nonneg (mul_nonneg hμG.le (hμ i)) (pow_nonneg hlam.le _)
  have hw_sum : ∑ i, w i = 1 := hroot
  have hw0_pos : 0 < w zeroIndex := by
    simp only [w, zeroIndex, hμ0, mul_one, zero_add, pow_one]
    exact div_pos hμG hlam
  have hw0_le : w zeroIndex ≤ 1 :=
    hw_sum ▸ single_le_sum (fun i _ ↦ hw_nonneg i) (mem_univ zeroIndex)
  have hu_succ (n : ℕ) : u (n + 1) = u n ᵥ* A := by
    dsimp only [u]
    rw [pow_succ, Matrix.vecMul_vecMul]
  have hv_zero (j : Fin nH) : v 0 j = if j = zeroIndex then 1 else 0 := by
    simp only [v, u, pow_zero, Matrix.vecMul_one, div_one, Pi.single_apply]
    split_ifs with h
    · subst h
      simp [zeroIndex]
    · simp
  have hv_succ_zero (n : ℕ) : v (n + 1) zeroIndex = ∑ i, w i * v n i := by
    dsimp only [v, w]
    rw [hu_succ, vecMul_householdMatrix_real, dite_eq_left rfl]
    simp only [zeroIndex, pow_zero, mul_one, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ lam n, pow_succ lam (i : ℕ)]
    field_simp [hlam.ne']
  have hv_succ_pos (n : ℕ) (j : Fin nH) (hj : j.val ≠ 0) :
      v (n + 1) j = v n ⟨j.val - 1, by omega⟩ := by
    dsimp only [v]
    rw [hu_succ, vecMul_householdMatrix_real, dite_eq_right hj]
    have hpow : lam ^ j.val = lam ^ (j.val - 1) * lam := by
      rw [← pow_succ, show j.val - 1 + 1 = j.val by omega]
    rw [hpow, pow_succ lam n]
    field_simp [hlam.ne']
  have hv_nonneg (n : ℕ) : ∀ j, 0 ≤ v n j := by
    induction n with
    | zero =>
      intro j
      rw [hv_zero]
      split_ifs <;> linarith
    | succ n ih =>
      intro j
      by_cases hj : j.val = 0
      · have hj' : j = zeroIndex := Fin.ext hj
        rw [hj', hv_succ_zero]
        exact sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (ih i)
      · rw [hv_succ_pos n j hj]
        exact ih _
  have hv_le_one (n : ℕ) : ∀ j, v n j ≤ 1 := by
    induction n with
    | zero =>
      intro j
      rw [hv_zero]
      split_ifs <;> linarith
    | succ n ih =>
      intro j
      by_cases hj : j.val = 0
      · have hj' : j = zeroIndex := Fin.ext hj
        rw [hj', hv_succ_zero]
        calc
          ∑ i, w i * v n i ≤ ∑ i, w i * 1 :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih i) (hw_nonneg i)
          _ = 1 := by simp [hw_sum]
      · rw [hv_succ_pos n j hj]
        exact ih _
  have hv_zero_ge (n : ℕ) : w zeroIndex ^ n ≤ v n zeroIndex := by
    induction n with
    | zero =>
      rw [pow_zero, hv_zero, ite_eq_left rfl]
    | succ n ih =>
      rw [pow_succ', hv_succ_zero]
      calc
        w zeroIndex * w zeroIndex ^ n ≤ w zeroIndex * v n zeroIndex :=
          mul_le_mul_of_nonneg_left ih hw0_pos.le
        _ ≤ ∑ i, w i * v n i :=
          single_le_sum (fun i _ ↦ mul_nonneg (hw_nonneg i) (hv_nonneg n i)) (mem_univ zeroIndex)
  have hv_shift : ∀ (k : ℕ) (n : ℕ) (hk : k < nH), k ≤ n →
      v n ⟨k, hk⟩ = v (n - k) zeroIndex := by
    intro k
    induction k with
    | zero =>
      intro n _ _
      simp [zeroIndex]
    | succ k ih =>
      intro n hk hle
      have hn' : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn']
      rw [hv_succ_pos (n - 1) ⟨k + 1, hk⟩ (Nat.succ_ne_zero k)]
      simpa only [Nat.add_sub_cancel, show n - 1 - k = n - (k + 1) by omega] using
        ih (n - 1) (by omega) (by omega)
  let c : ℝ := w zeroIndex ^ nH
  have hc_pos : 0 < c := pow_pos hw0_pos nH
  have hv_ge_c (k : ℕ) : ∀ j, c ≤ v (nH + k) j := by
    induction k with
    | zero =>
      intro j
      rw [Nat.add_zero]
      have hsh := hv_shift j.val nH j.isLt (Nat.le_of_lt j.isLt)
      change c ≤ v nH ⟨j.val, j.isLt⟩
      rw [hsh]
      calc
        c = w zeroIndex ^ nH := rfl
        _ ≤ w zeroIndex ^ (nH - j.val) :=
          pow_le_pow_of_le_one hw0_pos.le hw0_le (Nat.sub_le nH j.val)
        _ ≤ v (nH - j.val) zeroIndex := hv_zero_ge (nH - j.val)
    | succ k ih =>
      intro j
      rw [show nH + (k + 1) = (nH + k) + 1 by omega]
      by_cases hj : j.val = 0
      · have hj' : j = zeroIndex := Fin.ext hj
        rw [hj', hv_succ_zero]
        calc
          c = ∑ i, w i * c := by rw [← sum_mul, hw_sum, one_mul]
          _ ≤ ∑ i, w i * v (nH + k) i :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih i) (hw_nonneg i)
      · rw [hv_succ_pos (nH + k) j hj]
        exact ih _
  have hexp_eq (n : ℕ) : expectedCases μG μ n = lam / μG * v (n + 1) zeroIndex * lam ^ n := by
    have hmul : μG * expectedCases μG μ n = u (n + 1) zeroIndex := by
      rw [hu_succ, vecMul_householdMatrix_real, dite_eq_left rfl, expectedCases, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      change μG * (μ i * u n i) = u n i * (μG * μ i)
      ring
    have hv_def : u (n + 1) zeroIndex = v (n + 1) zeroIndex * lam ^ (n + 1) := by
      dsimp only [v]
      simp only [zeroIndex, pow_zero, mul_one]
      exact (div_mul_cancel₀ _ (pow_ne_zero _ hlam.ne')).symm
    have hexp_u : expectedCases μG μ n = u (n + 1) zeroIndex / μG :=
      (eq_div_iff hμG.ne').mpr (by linarith [hmul])
    rw [hexp_u, hv_def, pow_succ]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_mul_pow_rpow (div_pos (mul_pos hc_pos hlam) hμG) hlam)
    (tendsto_const_mul_pow_rpow (div_pos hlam hμG) hlam) ?_ ?_
  · filter_upwards [eventually_ge_atTop nH] with n hn
    have hpos_rpow : (0 : ℝ) ≤ (1 : ℝ) / n := by positivity
    refine Real.rpow_le_rpow (mul_nonneg (div_pos (mul_pos hc_pos hlam) hμG).le
      (pow_nonneg hlam.le n)) ?_ hpos_rpow
    rw [hexp_eq n]
    have hvn : c ≤ v (n + 1) zeroIndex := by
      have hk := hv_ge_c (n + 1 - nH) zeroIndex
      rwa [show nH + (n + 1 - nH) = n + 1 by omega] at hk
    have hscale : 0 ≤ lam / μG * lam ^ n := mul_nonneg (div_pos hlam hμG).le (pow_nonneg hlam.le n)
    calc
      c * lam / μG * lam ^ n = c * (lam / μG * lam ^ n) := by ring
      _ ≤ v (n + 1) zeroIndex * (lam / μG * lam ^ n) := mul_le_mul_of_nonneg_right hvn hscale
      _ = lam / μG * v (n + 1) zeroIndex * lam ^ n := by ring
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hpos_rpow : (0 : ℝ) ≤ (1 : ℝ) / n := by positivity
    rw [hexp_eq n]
    refine Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (div_pos hlam hμG).le (hv_nonneg (n + 1) zeroIndex))
        (pow_nonneg hlam.le n)) ?_ hpos_rpow
    have hscale : 0 ≤ lam / μG * lam ^ n := mul_nonneg (div_pos hlam hμG).le (pow_nonneg hlam.le n)
    calc
      lam / μG * v (n + 1) zeroIndex * lam ^ n = v (n + 1) zeroIndex * (lam / μG * lam ^ n) := by
        ring
      _ ≤ 1 * (lam / μG * lam ^ n) :=
        mul_le_mul_of_nonneg_right (hv_le_one (n + 1) zeroIndex) hscale
      _ = lam / μG * lam ^ n := one_mul _

/-- **`R₀` and `R*` have the same threshold** (Pellis, Ball and Trapman 2012, Section 2.3).
Let `n_H ≥ 1`, `μ_G > 0`, `μ_0 = 1` and `μ_i ≥ 0` for all `i`. Then
`ρ(A_{n_H}) < 1 ↔ R* < 1`, `ρ(A_{n_H}) = 1 ↔ R* = 1` and `1 < ρ(A_{n_H}) ↔ 1 < R*`, where
`R* = μ_G ∑_i μ_i`.

Source: Pellis, Ball and Trapman (2012), Section 2.3. -/
theorem spectralRadius_threshold (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) :
    (spectralRadiusReal (householdMatrix μG μ) < 1 ↔ householdR μG μ < 1) ∧
      (spectralRadiusReal (householdMatrix μG μ) = 1 ↔ householdR μG μ = 1) ∧
      (1 < spectralRadiusReal (householdMatrix μG μ) ↔ 1 < householdR μG μ) := by
  obtain ⟨⟨lam, ⟨hlam, hroot⟩, _⟩, hlam_eq⟩ :=
    existsUnique_root_eq_spectralRadius hnH μG μ hμG hμ0 hμ
  rw [← hlam_eq lam hlam hroot]
  let F (s : ℝ) := ∑ i, μG * μ i / s ^ ((i : ℕ) + 1)
  have hF_one : F 1 = householdR μG μ := by
    simp only [F, householdR, one_pow, div_one, mul_sum]
  have hF_lam : F lam = 1 := hroot
  have hanti : StrictAntiOn F (Set.Ioi 0) := by
    intro x hx y hy hxy
    apply sum_lt_sum
    · intro i _
      exact div_le_div_of_nonneg_left (mul_nonneg hμG.le (hμ i)) (pow_pos hx _)
        (pow_le_pow_left₀ hx.le hxy.le _)
    · refine ⟨⟨0, hnH⟩, mem_univ _, ?_⟩
      simp only [hμ0, mul_one, zero_add, pow_one]
      exact div_lt_div_of_pos_left hμG hx hxy
  refine ⟨?_, ?_, ?_⟩
  · calc
      lam < 1 ↔ F 1 < F lam := (hanti.lt_iff_gt zero_lt_one hlam).symm
      _ ↔ householdR μG μ < 1 := by rw [hF_one, hF_lam]
  · calc
      lam = 1 ↔ F lam = F 1 := (hanti.injOn.eq_iff hlam zero_lt_one).symm
      _ ↔ householdR μG μ = 1 := by rw [hF_lam, hF_one, eq_comm]
  · calc
      1 < lam ↔ F lam < F 1 := (hanti.lt_iff_gt hlam zero_lt_one).symm
      _ ↔ 1 < householdR μG μ := by rw [hF_lam, hF_one]

/-- **Survival of the household process iff `R₀ > 1`** (Pellis, Ball and Trapman 2012,
Section 2.1 and Section 2.3). Let `n_H ≥ 1`, `μ_G > 0`, `μ_0 = 1` and `μ_i ≥ 0` for all `i`, and let
`ν` be a probability law on `ℕ` for the number of households infected by one household, with
mean `R* = μ_G ∑_i μ_i` and `ν{1} ≠ 1`. Then the Galton–Watson process of infected households
with offspring law `ν` survives with positive probability (its extinction probability is
`< 1`) if and only if `1 < ρ(A_{n_H})`, the household `R₀`.

Source: Pellis, Ball and Trapman (2012), Section 2.1, property 1, and Section 2.3. -/
theorem extinctionProb_lt_one_iff (hnH : 0 < nH) (μG : ℝ) (μ : Fin nH → ℝ)
    (hμG : 0 < μG) (hμ0 : μ ⟨0, hnH⟩ = 1) (hμ : ∀ i, 0 ≤ μ i) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hmean : GaltonWatson.mean ν = ENNReal.ofReal (householdR μG μ))
    (h1 : ν {1} ≠ 1) :
    GaltonWatson.extinctionProb ν < 1 ↔ 1 < spectralRadiusReal (householdMatrix μG μ) := by
  have hle : GaltonWatson.extinctionProb ν ≤ 1 :=
    (GaltonWatson.isLeast_extinctionProb (ν := ν)).1.1.2
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, GaltonWatson.extinctionProb_eq_one_iff ν h1,
    hmean, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one, not_le,
    (spectralRadius_threshold hnH μG μ hμG hμ0 hμ).2.2]

end

end Domains.Biology.Epidemiology.HouseholdReproductionNumber
