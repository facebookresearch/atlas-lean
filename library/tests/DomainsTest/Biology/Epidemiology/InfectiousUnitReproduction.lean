/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.InfectiousUnitReproduction

/-! Tests for the mean reproductive matrix of infectious units: with one state, `P = (p)` and
`Φ = (φ)` give `M = (φ / (1 - p))` and `R₀ = φ / (1 - p)` for `p < 1` and `φ ≥ 0`; a singular
`1 - P` gives `M = 0`; the hypotheses of the renewal identity and of the Neumann series are
satisfiable (non-vacuity witnesses, including a transient `P` with a row summing to `1`); and
generation `0` has one individual of each type. -/

open Matrix

namespace DomainsTest.Biology.Epidemiology.InfectiousUnitReproduction

open Domains.Biology.Epidemiology.InfectiousUnitReproduction

/-- With one state, `1 - (p)` is the scalar matrix `(1 - p)`. -/
private lemma one_sub_smul_one (p : ℝ) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) - p • 1 = (1 - p) • 1 := by
  rw [sub_smul, one_smul]

/-- **One state:** for `p ≠ 1`, `P = (p)` and `Φ = (φ)` give `M = (φ / (1 - p))`. -/
private lemma meanReproductiveMatrix_smul_one {p : ℝ} (hp : p ≠ 1) (φ : ℝ) :
    meanReproductiveMatrix (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (φ • 1) =
      (φ / (1 - p)) • 1 := by
  have h1 : 1 - p ≠ 0 := sub_ne_zero.2 hp.symm
  have hinv : ((1 - p) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 - p)⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul, mul_one, inv_mul_cancel₀ h1, one_smul]
  rw [meanReproductiveMatrix, one_sub_smul_one, hinv, smul_mul_smul, mul_one, div_eq_inv_mul]

/-- The spectral radius of the real scalar matrix `(c)` is `|c|`. -/
private lemma spectralRadius_smul_one (c : ℝ) :
    spectralRadius ℂ ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ)) =
      ENNReal.ofReal |c| := by
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, Matrix.spectrum_smul_one,
    Set.union_singleton, iSup_insert, iSup_singleton]
  simp [← ENNReal.ofReal_coe_nnreal]

example {p : ℝ} (hp : p ≠ 1) (φ : ℝ) :
    meanReproductiveMatrix (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (φ • 1) =
      (φ / (1 - p)) • 1 :=
  meanReproductiveMatrix_smul_one hp φ

/-- **One state:** for `p < 1` and `φ ≥ 0`, `R₀ = φ / (1 - p)`. For `0 ≤ p < 1` it is the mean
number of offspring over a geometric number of sojourns. -/
example {p φ : ℝ} (hp : p < 1) (hφ : 0 ≤ φ) :
    basicReproductionNumber (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (φ • 1) = φ / (1 - p) := by
  rw [basicReproductionNumber, meanReproductiveMatrix_smul_one hp.ne φ,
    spectralRadius_smul_one, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (div_nonneg hφ (sub_nonneg.2 hp.le))]

/-- **Singular `1 - P`:** with `P = 1`, Mathlib's inverse of the zero matrix is `0`, so `M = 0`
and `R₀ = 0`. -/
example (Φ : Matrix (Fin 1) (Fin 1) ℝ) :
    meanReproductiveMatrix 1 Φ = 0 ∧ basicReproductionNumber 1 Φ = 0 := by
  have hM : meanReproductiveMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) Φ = 0 := by
    simp [meanReproductiveMatrix]
  refine ⟨hM, ?_⟩
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = (0 : ℝ) • 1 := by rw [zero_smul]
  rw [basicReproductionNumber, hM, h0, spectralRadius_smul_one]
  simp

/-- **Non-vacuity witness:** `P = (1/2)` has spectral radius `1/2 < 1`. -/
private lemma spectralRadius_half_lt_one :
    spectralRadius ℂ (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ)) <
      1 := by
  rw [spectralRadius_smul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)

example (Φ : Matrix (Fin 1) (Fin 1) ℝ) :
    meanReproductiveMatrix ((1 / 2 : ℝ) • 1) Φ =
      Φ + ((1 / 2 : ℝ) • 1) * meanReproductiveMatrix ((1 / 2 : ℝ) • 1) Φ :=
  meanReproductiveMatrix_eq_add_mul Φ
    (Matrix.isUnit_one_sub_of_spectralRadius_lt_one spectralRadius_half_lt_one)

example (Φ : Matrix (Fin 1) (Fin 1) ℝ) :
    HasSum (fun n : ℕ => ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ n * Φ)
      (meanReproductiveMatrix ((1 / 2 : ℝ) • 1) Φ) :=
  hasSum_pow_mul Φ spectralRadius_half_lt_one

/-- **A transient state with no recovery before moving:** `P = [[0, 1], [0, 0]]` has a first row
summing to `1`, yet `(1 + P) (1 - P) = 1`, so `M = (1 + P) Φ` and the renewal identity holds. -/
example (Φ : Matrix (Fin 2) (Fin 2) ℝ) :
    meanReproductiveMatrix !![0, 1; 0, 0] Φ = (1 + !![0, 1; 0, 0]) * Φ ∧
      meanReproductiveMatrix !![0, 1; 0, 0] Φ =
        Φ + !![0, 1; 0, 0] * meanReproductiveMatrix !![0, 1; 0, 0] Φ := by
  have hleft : (1 + !![(0 : ℝ), 1; 0, 0]) * (1 - !![0, 1; 0, 0]) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hinv : (1 - !![(0 : ℝ), 1; 0, 0])⁻¹ = 1 + !![0, 1; 0, 0] :=
    Matrix.inv_eq_left_inv hleft
  have hunit : IsUnit (1 - !![(0 : ℝ), 1; 0, 0]) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse hleft)
  exact ⟨by rw [meanReproductiveMatrix, hinv], meanReproductiveMatrix_eq_add_mul Φ hunit⟩

/-- Generation `0` has one ancestor of each type. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    expectedGenerationSize M 0 = Fintype.card ι := by
  simp [expectedGenerationSize, Matrix.one_apply]

end DomainsTest.Biology.Epidemiology.InfectiousUnitReproduction
