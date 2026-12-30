/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SingleComponentMomentHeritability

/-!
# Tests for the single-component moment estimator

A diagonal relationship matrix with unequal entries has a positive denominator even though
all off-diagonal entries vanish. The identity still admits the SKAT comparison.
-/

open Matrix MeasureTheory ProbabilityTheory WithLp
open MathlibExt.Biology.StatisticalGenetics
open MathlibExt.Biology.StatisticalGenetics.BurdenSKAT (skatQ skatKernel)

namespace SingleComponentMomentHeritabilityTest

private noncomputable def R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]

private theorem hR : R.PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

-- Both diagonal deviations enter the estimator; the denominator is two.
example (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] (h : ℝ)
    (hμ : MemLp id 2 μ) (hm : (∫ y, y ∂μ) = 0)
    (hc : ∀ i j, cov[fun y => y i, fun y => y j; μ] = GREMLREML.gremlCov R (h, 1 - h) i j) :
    (∫ y, (y 0 ^ 2 - y 1 ^ 2) / 2 ∂μ) = h := by
  have ht : R.trace = 2 := by norm_num [R, trace_diagonal, Fin.sum_univ_two]
  have hd : (R ^ 2).trace - (2 : ℕ) = (2 : ℝ) := by
    norm_num [R, diagonal_pow, trace_diagonal, Fin.sum_univ_two]
  have result := singleComponentMomentHeritability hR (by simpa using ht)
  have he := (result.2.1 (by rw [hd]; norm_num) μ h hμ hm hc).2
  rw [← he]
  apply integral_congr_ae
  filter_upwards with y
  rw [hd]
  simp [R, sub_mulVec, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  ring

-- The denominator vanishes for the identity, but the score still uses the full kernel.
example (y : EuclideanSpace ℝ (Fin 1)) :
    ¬ (0 : ℝ) < ((1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 2).trace - (1 : ℕ) ∧
      y 0 ^ 2 = skatQ (0 : Matrix (Fin 1) (Fin 0) ℝ) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ => 1) (ofLp y) := by
  have result := singleComponentMomentHeritability (n := 1) PosSemidef.one (by simp)
  refine ⟨mt result.1.mp (not_not.mpr rfl), ?_⟩
  simpa [dotProduct, sq] using result.2.2.2 1 1 (fun _ => 1) (by simp [skatKernel]) y

end SingleComponentMomentHeritabilityTest
