/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.RiccatiComparison
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for the comparison theorem for the discrete Riccati equation

* For every plant satisfying the hypotheses, the Riccati iterates from zero are subsolutions, so
  the theorem places them below `P`.
* For the scalar plant `x ↦ x + u` with `C = R = 1`, the solution is the golden ratio
  `(1 + √5) / 2`; the subsolution `3 / 2` and the supersolution `5 / 3` bracket it.
* With the larger state cost `2`, the solution of the scalar equation is `1 + √3`, and item 3 gives
  `(1 + √5) / 2 ≤ 1 + √3`.
-/

open Matrix Filter Topology

namespace CSLibExt.MachineLearning.LinearQuadraticRegulator

/-! ### The iterates from zero lie below `P` -/

-- The iterates `M_T` from zero satisfy `M_T ⪯ M_{T+1} = 𝓡(M_T)`, so the theorem gives `M_T ⪯ P`.
example {σ ι κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {C : Matrix κ σ ℝ} {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (hdet : IsDetectable C A) {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (hfix : riccatiMap A B (Cᵀ * C) R P = P) (T : ℕ) (x : σ → ℝ) :
    x ⬝ᵥ (riccatiCostToGo A B (Cᵀ * C) R 0 T *ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) := by
  have hQ : (Cᵀ * C).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self C
  exact (riccatiMap_comparison hR hdet hP hfix).2.1 _
    (riccatiCostToGo_posSemidef hQ hR PosSemidef.zero T)
    (fun y => riccatiCostToGo_zero_le_succ hQ hR y T) x

/-! ### The scalar plant `x ↦ x + u` -/

-- The scalar `c` as a `1 × 1` matrix.
private abbrev sc (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := c • 1

-- The zero `1 × 1` matrix is convergent: an eigenvector `v` of the zero map has `μ v = 0`.
private theorem isConvergent_zero' : IsConvergent (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := hv.apply_eq_smul
  simp only [Matrix.map_zero, map_zero, LinearMap.zero_apply] at h
  rcases smul_eq_zero.1 h.symm with h0 | h0
  · simp [h0]
  · exact absurd h0 hv.2

-- With `C = 1`, `L = -1` gives the zero matrix `A + L C`.
private theorem det1 : IsDetectable (sc 1) (sc 1) :=
  ⟨sc (-1), by convert isConvergent_zero' using 1; ext i j; fin_cases i; fin_cases j; simp⟩

private theorem transpose_mul_sc_one : (sc 1)ᵀ * sc 1 = sc 1 := by simp

-- For this plant and state cost `q`, `𝓡_q(m) = q + m - m² / (1 + m)`.
private theorem riccatiMap_sc (q : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    riccatiMap (sc 1) (sc 1) (sc q) (sc 1) (sc m) = sc (q + m - m ^ 2 / (1 + m)) := by
  have h1 : (1 + m) ≠ 0 := by positivity
  ext i j
  fin_cases i; fin_cases j
  simp [riccatiMap]
  field_simp

-- The golden ratio solves `p = 1 + p - p² / (1 + p)`, that is, `p² = p + 1`.
private theorem fixed_golden :
    riccatiMap (sc 1) (sc 1) ((sc 1)ᵀ * sc 1) (sc 1) (sc ((1 + √5) / 2)) = sc ((1 + √5) / 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [transpose_mul_sc_one, riccatiMap_sc 1 (by positivity)]
  congr 1
  have hp : 0 < 1 + (1 + √5) / 2 := by positivity
  field_simp
  nlinarith [h5]

-- `1 + √3` solves `p = 2 + p - p² / (1 + p)`, that is, `p² = 2 p + 2`.
private theorem fixed_two :
    riccatiMap (sc 1) (sc 1) (sc 2) (sc 1) (sc (1 + √3)) = sc (1 + √3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [riccatiMap_sc 2 (by positivity)]
  congr 1
  have hp : 0 < 1 + (1 + √3) := by positivity
  field_simp
  nlinarith [h3]

private theorem psd_sc {c : ℝ} (hc : 0 ≤ c) : (sc c).PosSemidef := PosSemidef.one.smul hc

private theorem quad_sc (c : ℝ) (x : Fin 1 → ℝ) : x ⬝ᵥ (sc c *ᵥ x) = c * x 0 ^ 2 := by
  simp [dotProduct, Matrix.smul_mulVec, sq]
  ring

private theorem posDef_sc_one : (sc 1).PosDef := by simpa using PosDef.one

-- `5 / 3` is a supersolution, `𝓡(5 / 3) = 13 / 8`, so the golden ratio is at most `5 / 3`.
example : (1 + √5) / 2 ≤ 5 / 3 := by
  have h := (riccatiMap_comparison posDef_sc_one det1 (psd_sc (by positivity))
    fixed_golden).1 (sc (5 / 3)) (psd_sc (by norm_num)) (fun x => by
      rw [transpose_mul_sc_one, riccatiMap_sc 1 (by norm_num), quad_sc, quad_sc]
      nlinarith [sq_nonneg (x 0)]) (fun _ => 1)
  simpa [quad_sc] using h

-- `3 / 2` is a subsolution, `𝓡(3 / 2) = 8 / 5`, so the golden ratio is at least `3 / 2`.
example : 3 / 2 ≤ (1 + √5) / 2 := by
  have h := (riccatiMap_comparison posDef_sc_one det1 (psd_sc (by positivity))
    fixed_golden).2.1 (sc (3 / 2)) (psd_sc (by norm_num)) (fun x => by
      rw [transpose_mul_sc_one, riccatiMap_sc 1 (by norm_num), quad_sc, quad_sc]
      nlinarith [sq_nonneg (x 0)]) (fun _ => 1)
  simpa [quad_sc] using h

-- The state cost `2 ⪰ 1` has the solution `1 + √3`, so the golden ratio is at most `1 + √3`.
example : (1 + √5) / 2 ≤ 1 + √3 := by
  have h := (riccatiMap_comparison posDef_sc_one det1 (psd_sc (by positivity))
    fixed_golden).2.2 (sc 2) (sc (1 + √3)) (fun x => by
      rw [transpose_mul_sc_one, quad_sc, quad_sc]
      nlinarith [sq_nonneg (x 0)]) (psd_sc (by positivity)) fixed_two (fun _ => 1)
  simpa [quad_sc] using h

end CSLibExt.MachineLearning.LinearQuadraticRegulator
