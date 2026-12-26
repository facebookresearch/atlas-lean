/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Temperature-dependent reproduction number for a mosquito-borne virus

This module proves `R0_temperature_formula`: for the reduced Ross–Macdonald
next-generation model specified by `infectionMatrix` and `removalMatrix`, with
positive `N` and `r`, positive `μ T` and `PDR T` on `D`, nonnegative `a T`,
`b T`, `c T`, `EFD T` and `MDR T` on `D`, and `pEA T ∈ [0, 1]` on `D`, the
existing matrix `R0` at each `T ∈ D` equals `sqrt (a T ^ 2 * b T * c T *
Real.exp (-μ T / PDR T) * EFD T * pEA T * MDR T / (N * r * μ T ^ 3))`.
The temperature-only curve `q` determines `R0` up to the positive constant
`k = 1 / sqrt (N * r)`; the reported normalization `q / M` is conditional on
an attained positive maximum `M`, lies in `[0, 1]`, attains `1`, and preserves
positivity. At each `T ∈ D`, `0 < R0` holds exactly when `a T`, `b T`, `c T`,
`EFD T`, `pEA T` and `MDR T` are all positive.

## Main results

* `infectionMatrix`, `removalMatrix`: the new-infection and removal matrices of
  the reduced two-type model.
* `R0_temperature_formula`: the square-root formula, the `k`-factorization, the
  normalization, and the positivity characterization.

## References

* Ryan SJ, Carlson CJ, Mordecai EA, Johnson LR, "Global expansion and
  redistribution of Aedes-borne virus transmission risk with climate change",
  PLOS Neglected Tropical Diseases 13:e0007213 (2019),
  "The temperature dependent R0 model",
  https://doi.org/10.1371/journal.pntd.0007213.
* Mordecai EA, Cohen JM, Evans MV, et al., "Detecting the impact of temperature
  on transmission of Zika, dengue, and chikungunya using mechanistic models",
  PLOS Neglected Tropical Diseases 11:e0005568 (2017),
  https://doi.org/10.1371/journal.pntd.0005568.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace WantedExt.Biology.TemperatureDependentReproductionNumberWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The new-infection matrix of the reduced two-type model (index `0` humans, index `1`
mosquitoes). Its diagonal is zero. Entry `(0, 1)` is `a * b * exp (-μ / PDR)`, the rate at which
one infectious mosquito infects humans, where `exp (-μ / PDR)` is the mosquito's probability of
surviving the extrinsic incubation period `1 / PDR`. Entry `(1, 0)` is `a * c * M / N`, the rate
at which one infectious human infects mosquitoes, where `M = EFD * pEA * MDR / μ ^ 2` is the
disease-free adult mosquito abundance.
See Ryan et al. (2019), DOI: https://doi.org/10.1371/journal.pntd.0007213. -/
noncomputable def infectionMatrix (a b c μ PDR EFD pEA MDR N : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, a * b * Real.exp (-μ / PDR);
    a * c * (EFD * pEA * MDR / μ ^ 2) / N, 0]

/-- Human recovery and adult mosquito mortality rates in the reduced two-type model. -/
def removalMatrix (r μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r, 0; 0, μ]

/-- Complexification of an antidiagonal `2 × 2` real matrix is antidiagonal. -/
private theorem map_antidiag (x y : ℝ) :
    ((!![0, x; y, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))
      = !![0, (x : ℂ); (y : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply]

/-- An eigenvalue of an antidiagonal `2 × 2` complex matrix squares to the product of the
off-diagonal entries, via its characteristic polynomial. -/
private theorem spectrum_antidiag (x y : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (!![0, (x : ℂ); (y : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ)
      ↔ μ ^ 2 = (x : ℂ) * (y : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hmat : Matrix.scalar (Fin 2) μ - !![0, (x : ℂ); (y : ℂ), 0]
      = !![μ - 0, 0 - (x : ℂ); 0 - (y : ℂ), μ - 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, Matrix.sub_apply]
  unfold Polynomial.IsRoot
  rw [Matrix.eval_charpoly, hmat, Matrix.det_fin_two_of]
  simp only [sub_zero, zero_sub, neg_mul_neg, pow_two]
  exact sub_eq_zero

/-- Spectral radius of a complexified antidiagonal `2 × 2` matrix with nonnegative entries:
every eigenvalue has norm at most `√(x * y)`, attained at `√(x * y)`. -/
private theorem spectralRadius_antidiag (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    spectralRadius ℂ ((!![0, x; y, 0] : Matrix (Fin 2) (Fin 2) ℝ).map
        (algebraMap ℝ ℂ))
      = ENNReal.ofReal (Real.sqrt (x * y)) := by
  rw [map_antidiag, spectralRadius_eq_of_unital]
  simp only [eNorm_eq_nnNorm]
  apply le_antisymm
  · apply iSup₂_le
    intro μ hμ
    rw [spectrum_antidiag] at hμ
    have h2 : (‖μ‖ ^ 2 : ℝ) = x * y := by
      have e : (‖μ‖ ^ 2 : ℝ) = ‖μ ^ 2‖ := (norm_pow μ 2).symm
      rw [e, hμ, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hx hy)]
    have hle : ‖μ‖ ≤ Real.sqrt (x * y) :=
      (Real.le_sqrt (norm_nonneg μ) (mul_nonneg hx hy)).mpr h2.le
    have hcoe : ((‖μ‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    rw [hcoe]
    exact ENNReal.ofReal_le_ofReal hle
  · have hmem : ((Real.sqrt (x * y) : ℝ) : ℂ) ∈
        spectrum ℂ (!![0, (x : ℂ); (y : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [spectrum_antidiag]
      have hsq : (Real.sqrt (x * y)) ^ 2 = x * y :=
        Real.sq_sqrt (mul_nonneg hx hy)
      calc (((Real.sqrt (x * y) : ℝ)) : ℂ) ^ 2
          = (((Real.sqrt (x * y)) ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ _).symm
        _ = ((x * y : ℝ) : ℂ) := by rw [hsq]
        _ = (x : ℂ) * (y : ℂ) := Complex.ofReal_mul _ _
    have hval : ENNReal.ofReal (Real.sqrt (x * y))
        = ((‖(((Real.sqrt (x * y) : ℝ)) : ℂ)‖₊ : ℝ≥0) : ℝ≥0∞) := by
      have h1 : ‖(((Real.sqrt (x * y) : ℝ)) : ℂ)‖ = Real.sqrt (x * y) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h2 : (‖(((Real.sqrt (x * y) : ℝ)) : ℂ)‖₊ : ℝ) = Real.sqrt (x * y) := by
        rw [coe_nnNorm]; exact h1
      rw [← ENNReal.ofReal_coe_nnreal, h2]
    rw [hval]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ
      (!![0, (x : ℂ); (y : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ)) =>
        ((‖k‖₊ : ℝ≥0) : ℝ≥0∞)) _ hmem

/-- Pointwise square-root formula for `R0` of the Ross–Macdonald matrices, from the explicit
inverse of the diagonal removal matrix and the antidiagonal spectral radius. -/
private theorem R0_eq_sqrt_formula (a b c μ PDR EFD pEA MDR N r : ℝ)
    (hN : 0 < N) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hμ : 0 < μ)
    (hEFD : 0 ≤ EFD) (hpEA : 0 ≤ pEA) (hMDR : 0 ≤ MDR) :
    R0 (infectionMatrix a b c μ PDR EFD pEA MDR N) (removalMatrix r μ)
      = Real.sqrt (a ^ 2 * b * c * Real.exp (-μ / PDR) * EFD * pEA * MDR /
        (N * r * μ ^ 3)) := by
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  have hN0 : N ≠ 0 := ne_of_gt hN
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hVinv : (removalMatrix r μ)⁻¹ = !![r⁻¹, 0; 0, μ⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [removalMatrix, Matrix.mul_apply,
        mul_inv_cancel₀ hr0, mul_inv_cancel₀ hμ0]
  have hK : infectionMatrix a b c μ PDR EFD pEA MDR N * (removalMatrix r μ)⁻¹
      = !![0, (a * b * Real.exp (-μ / PDR)) * μ⁻¹;
        (a * c * (EFD * pEA * MDR / μ ^ 2) / N) * r⁻¹, 0] := by
    rw [hVinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [infectionMatrix, Matrix.mul_apply]
  have hx : 0 ≤ (a * b * Real.exp (-μ / PDR)) * μ⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) (Real.exp_pos _).le)
      (inv_nonneg.mpr hμ.le)
  have hy : 0 ≤ (a * c * (EFD * pEA * MDR / μ ^ 2) / N) * r⁻¹ := by
    apply mul_nonneg _ (inv_nonneg.mpr hr.le)
    apply div_nonneg _ hN.le
    apply mul_nonneg (mul_nonneg ha hc)
    apply div_nonneg _ (sq_nonneg μ)
    exact mul_nonneg (mul_nonneg hEFD hpEA) hMDR
  unfold R0
  rw [hK, spectralRadius_antidiag _ _ hx hy,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  congr 1
  have hμ20 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ0
  field_simp

/-- Positivity of the square-root argument holds exactly when every transmission-enabling
trait is positive; the denominator is positive and the exponential factor never vanishes. -/
private theorem sqrt_arg_pos_iff (a b c E F p m N r μ : ℝ)
    (hN : 0 < N) (hr : 0 < r) (hμ : 0 < μ) (hE : 0 < E)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : 0 ≤ F) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    0 < a ^ 2 * b * c * E * F * p * m / (N * r * μ ^ 3) ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < F ∧ 0 < p ∧ 0 < m := by
  have hden : 0 < N * r * μ ^ 3 := by positivity
  rw [div_pos_iff_of_pos_right hden]
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne ha ?_, lt_of_le_of_ne hb ?_, lt_of_le_of_ne hc ?_,
      lt_of_le_of_ne hF ?_, lt_of_le_of_ne hp ?_, lt_of_le_of_ne hm ?_⟩ <;>
      intro h0 <;> subst h0 <;> simp at h
  · rintro ⟨ha', hb', hc', hF', hp', hm'⟩
    positivity

/-- Normalization of a curve determined up to a positive constant by an attained positive
maximum: the rescaled curve lies in `[0, 1]`, attains `1`, and preserves positivity. -/
private theorem normalized_of_isGreatest (R q : ℝ → ℝ) (D : Set ℝ) (k M : ℝ)
    (hk : 0 < k) (hMpos : 0 < M)
    (hRkq : ∀ T ∈ D, R T = k * q T)
    (hq_nonneg : ∀ T ∈ D, 0 ≤ q T)
    (hM : IsGreatest (q '' D) M) :
    (∀ T ∈ D, R T / (k * M) = q T / M ∧
      q T / M ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < q T / M ↔ 0 < R T)) ∧
    ∃ T ∈ D, q T / M = 1 := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hM0 : M ≠ 0 := ne_of_gt hMpos
  have hkM0 : k * M ≠ 0 := mul_ne_zero hk0 hM0
  refine ⟨?_, ?_⟩
  · intro T hT
    have hqT : q T ≤ M :=
      (mem_upperBounds.mp hM.2) _ (Set.mem_image_of_mem q hT)
    refine ⟨?_, ?_, ?_⟩
    · rw [hRkq T hT]
      field_simp
    · refine ⟨?_, ?_⟩
      · exact div_nonneg (hq_nonneg T hT) hMpos.le
      · exact div_le_one_of_le₀ hqT hMpos.le
    · rw [hRkq T hT, div_pos_iff_of_pos_right hMpos, mul_pos_iff_of_pos_left hk]
  · obtain ⟨T, hT, hqT⟩ := (Set.mem_image q D M).mp hM.1
    exact ⟨T, hT, by rw [hqT]; exact div_self hM0⟩

/-- **Temperature-dependent reproduction number for a mosquito-borne virus.**
For the reduced Ross–Macdonald next-generation model specified by `infectionMatrix` and
`removalMatrix`, the existing matrix `R0` equals the displayed square-root formula.
Here `a` is biting rate, `b * c` is vector competence, `μ` is adult mosquito mortality,
`PDR` is pathogen development rate, `EFD` is eggs per female per day, `pEA` is egg-to-adult
survival probability, and `MDR` is egg-to-adult development rate. Human population `N`
and recovery rate `r` are positive and independent of temperature.

Nonnegative traits may vanish; denominators `μ` and `PDR` are strictly positive on `D`.
The temperature-only curve `q` determines `R0` up to the positive constant
`k = 1 / sqrt (N * r)`. The reported normalization `q / M` is conditional on an attained
positive maximum `M` on the chosen temperature domain `D`; temperature dependence alone
does not ensure such a maximum. This normalized curve lies in `[0,1]`, attains `1`, and
preserves positivity. Positivity means all transmission-enabling traits are positive:
temperature does not by itself preclude transmission; it does not assert an epidemic.

Sources: Ryan SJ, Carlson CJ, Mordecai EA, Johnson LR, "Global expansion and redistribution
of Aedes-borne virus transmission risk with climate change", PLOS Neglected Tropical Diseases
13:e0007213 (2019), "The temperature dependent R0 model",
https://doi.org/10.1371/journal.pntd.0007213; Mordecai EA, Cohen JM, Evans MV, et al.,
"Detecting the impact of temperature on transmission of Zika, dengue, and chikungunya using
mechanistic models", PLOS Neglected Tropical Diseases 11:e0005568 (2017),
https://doi.org/10.1371/journal.pntd.0005568. -/
public theorem R0_temperature_formula (D : Set ℝ)
    (a b c μ PDR EFD pEA MDR : ℝ → ℝ) (N r : ℝ)
    (hN : 0 < N) (hr : 0 < r)
    (ha : ∀ T ∈ D, 0 ≤ a T) (hb : ∀ T ∈ D, 0 ≤ b T)
    (hc : ∀ T ∈ D, 0 ≤ c T) (hμ : ∀ T ∈ D, 0 < μ T)
    (hPDR : ∀ T ∈ D, 0 < PDR T) (hEFD : ∀ T ∈ D, 0 ≤ EFD T)
    (hpEA : ∀ T ∈ D, pEA T ∈ Set.Icc (0 : ℝ) 1)
    (hMDR : ∀ T ∈ D, 0 ≤ MDR T) :
    let R := fun T => R0 (infectionMatrix (a T) (b T) (c T) (μ T) (PDR T)
      (EFD T) (pEA T) (MDR T) N) (removalMatrix r (μ T))
    let q := fun T => Real.sqrt
      (a T ^ 2 * b T * c T * Real.exp (-μ T / PDR T) * EFD T * pEA T * MDR T /
        μ T ^ 3)
    let k := 1 / Real.sqrt (N * r)
    (∀ T ∈ D, R T = Real.sqrt
      (a T ^ 2 * b T * c T * Real.exp (-μ T / PDR T) * EFD T * pEA T * MDR T /
        (N * r * μ T ^ 3))) ∧
    (0 < k ∧ ∀ T ∈ D, R T = k * q T) ∧
    (∀ (M : ℝ), IsGreatest (q '' D) M → 0 < M →
      (∀ T ∈ D, R T / (k * M) = q T / M ∧
        q T / M ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < q T / M ↔ 0 < R T)) ∧
      ∃ T ∈ D, q T / M = 1) ∧
    (∀ T ∈ D, 0 < R T ↔
      0 < a T ∧ 0 < b T ∧ 0 < c T ∧ 0 < EFD T ∧ 0 < pEA T ∧ 0 < MDR T) := by
  have _ : ∀ T ∈ D, 0 < PDR T := hPDR
  have hform : ∀ T ∈ D, R0 (infectionMatrix (a T) (b T) (c T) (μ T) (PDR T)
      (EFD T) (pEA T) (MDR T) N) (removalMatrix r (μ T)) = Real.sqrt
      (a T ^ 2 * b T * c T * Real.exp (-μ T / PDR T) * EFD T * pEA T * MDR T /
        (N * r * μ T ^ 3)) := by
    intro T hT
    exact R0_eq_sqrt_formula _ _ _ _ _ _ _ _ _ _ hN hr (ha T hT) (hb T hT)
      (hc T hT) (hμ T hT) (hEFD T hT) (hpEA T hT).1 (hMDR T hT)
  have hkpos : 0 < 1 / Real.sqrt (N * r) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hN hr))
  have hfactor : ∀ T ∈ D, R0 (infectionMatrix (a T) (b T) (c T) (μ T) (PDR T)
      (EFD T) (pEA T) (MDR T) N) (removalMatrix r (μ T))
      = (1 / Real.sqrt (N * r)) * Real.sqrt
        (a T ^ 2 * b T * c T * Real.exp (-μ T / PDR T) * EFD T * pEA T * MDR T /
          μ T ^ 3) := by
    intro T hT
    have haT := ha T hT
    have hbT := hb T hT
    have hcT := hc T hT
    have hμT := hμ T hT
    have hET := hEFD T hT
    have hpT := (hpEA T hT).1
    have hmT := hMDR T hT
    have hNr : 0 < N * r := mul_pos hN hr
    have hX : 0 ≤ a T ^ 2 * b T * c T * Real.exp (-μ T / PDR T) * EFD T *
        pEA T * MDR T / μ T ^ 3 := by
      apply div_nonneg _ (pow_nonneg hμT.le 3)
      positivity
    have hid : a T ^ 2 * b T * c T * Real.exp (-μ T / PDR T) * EFD T * pEA T *
        MDR T / (N * r * μ T ^ 3)
        = (a T ^ 2 * b T * c T * Real.exp (-μ T / PDR T) * EFD T * pEA T *
          MDR T / μ T ^ 3) / (N * r) := by
      have hμ0 : μ T ≠ 0 := ne_of_gt hμT
      have hNr0 : N * r ≠ 0 := ne_of_gt hNr
      have hμ30 : μ T ^ 3 ≠ 0 := pow_ne_zero 3 hμ0
      have hden0 : N * r * μ T ^ 3 ≠ 0 := mul_ne_zero hNr0 hμ30
      field_simp
    rw [hform T hT, hid, Real.sqrt_div hX, one_div]
    ring
  have hpos : ∀ T ∈ D, (0 < R0 (infectionMatrix (a T) (b T) (c T) (μ T) (PDR T)
      (EFD T) (pEA T) (MDR T) N) (removalMatrix r (μ T)) ↔
      0 < a T ∧ 0 < b T ∧ 0 < c T ∧ 0 < EFD T ∧ 0 < pEA T ∧ 0 < MDR T) := by
    intro T hT
    rw [hform T hT, Real.sqrt_pos]
    exact sqrt_arg_pos_iff _ _ _ _ _ _ _ _ _ _ hN hr (hμ T hT) (Real.exp_pos _)
      (ha T hT) (hb T hT) (hc T hT) (hEFD T hT) (hpEA T hT).1 (hMDR T hT)
  refine ⟨fun T hT => hform T hT, ⟨hkpos, fun T hT => hfactor T hT⟩,
    fun M hM hMpos => normalized_of_isGreatest _ _ _ _ _ hkpos hMpos hfactor
      (fun T _ => Real.sqrt_nonneg _) hM,
    fun T hT => hpos T hT⟩

end WantedExt.Biology.TemperatureDependentReproductionNumberWanted
