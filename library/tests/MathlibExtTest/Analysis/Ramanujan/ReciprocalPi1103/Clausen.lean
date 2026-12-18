/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.ClausenAnalytic
import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.ClausenFormal
import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.HypergeometricReduction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for Clausen's relation and the `₃F₂(1/2, 1/4, 3/4; 1, 1)` coefficients
-/

namespace MathlibExtTest.Analysis.Ramanujan

open MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

open MetaMathlibExt.GeneralizedHypergeometric PowerSeries
open scoped MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Ramanujan1103

/-! ### The coefficient `(1/2)ₙ (1/4)ₙ (3/4)ₙ / (n!)³` -/

example : ramanujanCoeff 0 = 1 := by simp

example : ramanujanCoeff 1 = 3 / 32 := by
  rw [Ramanujan1103.ramanujanCoeff_eq]; norm_num

example : ramanujanCoeff 2 = 315 / 8192 := by
  rw [Ramanujan1103.ramanujanCoeff_eq]; norm_num [ascPochhammer_succ_eval, Nat.factorial]

example (n : ℕ) : 0 ≤ ramanujanCoeff n ∧ ramanujanCoeff n ≤ 1 :=
  ⟨Ramanujan1103.ramanujanCoeff_nonneg n, Ramanujan1103.ramanujanCoeff_le_one n⟩

example (z : ℝ) : ramanujanSeries z = ∑' n : ℕ, ramanujanCoeff n * z ^ n :=
  Ramanujan1103.ramanujanSeries_eq_tsum z

/-! ### `powerSeries_clausen` -/

/-- The coefficient of `X` on the right of the formal identity is `2 · (3/16) = 3/8`. -/
example : coeff 1 ((PowerSeries.mk (generalizedHypergeometricCoefficient
    ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ) ({1, 1} : Multiset ℝ))).subst
      ((4 : ℝ⟦X⟧) * PowerSeries.X * (1 - PowerSeries.X))) = 3 / 8 := by
  rw [← Clausen1103.powerSeries_clausen, sq, coeff_mul, Finset.Nat.antidiagonal_succ]
  norm_num [ordinaryHypergeometricCoefficient]

/-! ### `clausen_relation` -/

/-- At `x = 1/4`: `₂F₁(1/4, 3/4; 1; 1/4)² = ₃F₂(1/2, 1/4, 3/4; 1, 1; 3/4)`. -/
example : ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 (1 / 4) ^ 2 =
    (generalizedHypergeometricSeries (A := ℝ) ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ)
      ({1, 1} : Multiset ℝ)).sum (3 / 4) := by
  have h := Clausen1103.clausen_relation (1 / 4)
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2])
    (by norm_num)
  norm_num at h ⊢
  exact h

/-- A negative input: at `x = -1/10`, `4x(1 - x) = -11/25`. -/
example : ordinaryHypergeometric (1 / 4 : ℝ) (3 / 4) 1 (-1 / 10) ^ 2 =
    (generalizedHypergeometricSeries (A := ℝ) ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ)
      ({1, 1} : Multiset ℝ)).sum (-11 / 25) := by
  have h := Clausen1103.clausen_relation (-1 / 10)
    (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2])
    (by norm_num)
  norm_num at h ⊢
  exact h

/-! ### `HypergeometricReduction` -/

example : HasDerivAt ramanujanSeries (deriv ramanujanSeries (1 / 2)) (1 / 2) :=
  Ramanujan1103.ramanujanSeries_hasDerivAt (by norm_num) (by norm_num)

example : HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) *
      MathlibExt.Analysis.Ramanujan.ramanujan1103Term n)
    (2206 * Real.sqrt 2 / 9801 * ramanujanSeries (1 / 99 ^ 4) +
      52780 * Real.sqrt 2 / 9801 * (1 / 99 ^ 4) * deriv ramanujanSeries (1 / 99 ^ 4)) :=
  Ramanujan1103.hasSum_ramanujan1103_differential

end MathlibExtTest.Analysis.Ramanujan
