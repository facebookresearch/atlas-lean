/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi

/-! # Tests for the two-dissection of the square of Euler's product -/

open MetaMathlibExt QPochhammer

-- At q = 0, independently compute the values of the square and the two terms on the right.
example : qPochhammerInfRaw 0 0 ^ 2 = 1 ∧
    qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 5 /
      (qPochhammerInfRaw 0 0 ^ 2 * qPochhammerInfRaw 0 0 ^ 2) = 1 ∧
    (2 : ℂ) * 0 * qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 2 /
      qPochhammerInfRaw 0 0 = 0 := by
  have h : qPochhammerInfRaw 0 0 = 1 := by rw [qPochhammerInfRaw_eq_tprod]; simp
  simp [h]

-- For the first odd summand (index 1), negating both arguments negates the term.
example (q : ℂ) : ramanujanThetaTerm (-q) (-q) 1 = -q :=
  ramanujanThetaTerm_one (-q) (-q)

-- Euler's pentagonal series gives the linear coefficient of the diagonal product.
private theorem eulerProduct_hasDerivAt_zero :
    HasDerivAt (fun q : ℂ => qPochhammerInfRaw q q) (-1) 0 := by
  let c (n : ℕ) := PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    by_cases h : n ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := h
      simp [c, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [c, PowerSeries.coeff_pentagonalSeries_eq_zero ℂ h]
  have hr : 1 ≤ p.radius := by
    simpa using p.le_radius_of_bound 1 (r := 1) (fun n => by
      simpa [p, FormalMultilinearSeries.ofScalars_norm] using hc n)
  have hp : HasFPowerSeriesOnBall (fun q : ℂ => qPochhammerInfRaw q q) p 0 1 := by
    refine ⟨hr, zero_lt_one, ?_⟩
    intro y hy
    have hy' : ‖y‖ < 1 := by
      simpa only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] using hy
    have he : eulerFunction y = qPochhammerInfRaw y y := by
      rw [eulerFunction_eq_tprod hy', qPochhammerInfRaw_eq_tprod]
      simp only [pow_succ']
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq', smul_eq_mul, zero_add, he] using
      hasSum_eulerFunction_pentagonalSeries hy'
  have hc₁ : c 1 = -1 := by
    have h := PowerSeries.coeff_pentagonalSeries_pentagonal ℂ (1 : ℤ)
    rw [show pentagonal (1 : ℤ) = 1 by norm_num [pentagonal_def]] at h
    simpa [c, Int.coe_negOnePow] using h
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, hc₁] using hp.hasFPowerSeriesAt.hasDerivAt

-- Differentiate the two actual product expressions separately; the even part contributes
-- zero and the odd part contributes −2 on the right.
example :
    HasDerivAt (fun q : ℂ => qPochhammerInfRaw q q ^ 2) (-2) 0 ∧
    HasDerivAt (fun q : ℂ => qPochhammerInfRaw (q ^ 2) (q ^ 2) *
          qPochhammerInfRaw (q ^ 8) (q ^ 8) ^ 5 /
        (qPochhammerInfRaw (q ^ 4) (q ^ 4) ^ 2 * qPochhammerInfRaw (q ^ 16) (q ^ 16) ^ 2) -
      2 * q * qPochhammerInfRaw (q ^ 2) (q ^ 2) * qPochhammerInfRaw (q ^ 16) (q ^ 16) ^ 2 /
        qPochhammerInfRaw (q ^ 8) (q ^ 8)) (-2) 0 := by
  have h0 : qPochhammerInfRaw 0 0 = 1 := by rw [qPochhammerInfRaw_eq_tprod]; simp
  refine ⟨by simpa [h0] using eulerProduct_hasDerivAt_zero.fun_pow 2, ?_⟩
  let F (k : ℕ) (q : ℂ) := qPochhammerInfRaw (q ^ k) (q ^ k)
  have hF (k : ℕ) (hk : 1 < k) : HasDerivAt (F k) 0 0 := by
    have hz : (0 : ℂ) ^ k = 0 := zero_pow (by omega)
    have h := eulerProduct_hasDerivAt_zero.comp_of_eq 0 (hasDerivAt_pow k (0 : ℂ)) hz.symm
    simpa [F, Function.comp_def, zero_pow (show k - 1 ≠ 0 by omega)] using h
  have v (k : ℕ) (hk : k ≠ 0) : F k 0 = 1 := by simp [F, zero_pow hk, h0]
  have h₂ := hF 2 (by decide)
  have h₄ := hF 4 (by decide)
  have h₈ := hF 8 (by decide)
  have h₁₆ := hF 16 (by decide)
  have hEven := (h₂.mul (h₈.pow 5)).div ((h₄.pow 2).mul (h₁₆.pow 2)) (by simp [v])
  have hTwo := (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
  have hOdd := ((hTwo.mul h₂).mul (h₁₆.pow 2)).div h₈ (by simp [v])
  have h := hEven.sub hOdd
  norm_num [v, id_eq] at h
  exact h

-- Client: apply the public identity at nonzero q as well as at the boundary.
example (q : ℂ) (hq : ‖q‖ < 1) : qPochhammerInfRaw q q ^ 2 =
    qPochhammerInfRaw (q ^ 2) (q ^ 2) * qPochhammerInfRaw (q ^ 8) (q ^ 8) ^ 5 /
      (qPochhammerInfRaw (q ^ 4) (q ^ 4) ^ 2 * qPochhammerInfRaw (q ^ 16) (q ^ 16) ^ 2) -
    2 * q * qPochhammerInfRaw (q ^ 2) (q ^ 2) * qPochhammerInfRaw (q ^ 16) (q ^ 16) ^ 2 /
      qPochhammerInfRaw (q ^ 8) (q ^ 8) := qPochhammer_two_dissection_square q hq

-- Client: the public dissection applies at the center of the disk.
example : qPochhammerInfRaw 0 0 ^ 2 =
    qPochhammerInfRaw 0 0 * qPochhammerInfRaw 0 0 ^ 5 /
      (qPochhammerInfRaw 0 0 ^ 2 * qPochhammerInfRaw 0 0 ^ 2) := by
  simpa using qPochhammer_two_dissection_square 0 (by simp)
