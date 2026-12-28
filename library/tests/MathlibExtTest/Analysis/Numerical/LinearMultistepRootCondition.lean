/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LinearMultistep
import MathlibExt.Analysis.Numerical.LinearMultistepRootCondition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum

/-! Examples of the root condition for methods constructed from their coefficients. -/

namespace MathlibExt.Analysis.Numerical

open LinearMultistepData Polynomial

private noncomputable def oneStep (β : Fin 2 → ℝ) : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 1] β (by norm_num [Fin.last]) (Or.inl (by norm_num))

private theorem oneStep_rootCondition (β : Fin 2 → ℝ) : (oneStep β).SatisfiesRootCondition := by
  apply satisfiesRootCondition_of_rho_eq_X_pow_mul _ 0
  simp only [pow_zero, one_mul]
  ext i
  rcases i with _ | _ | i <;> norm_num [oneStep, coeff_rho, coeff_sub, coeff_X, coeff_one]

-- Explicit Euler, implicit Euler and trapezium have different second characteristic polynomials.
example : (oneStep ![1, 0]).SatisfiesRootCondition := oneStep_rootCondition _
example : (oneStep ![0, 1]).SatisfiesRootCondition := oneStep_rootCondition _
example : (oneStep ![1 / 2, 1 / 2]).SatisfiesRootCondition := oneStep_rootCondition _

-- Four-step Adams–Bashforth, with coefficients ordered from the oldest to the newest sample.
example : (linearMultistepMethod 4 (by decide) ![0, 0, 0, -1, 1]
    ![-9 / 24, 37 / 24, -59 / 24, 55 / 24, 0]
    (by norm_num [Fin.last]) (Or.inr (by norm_num))).SatisfiesRootCondition := by
  apply satisfiesRootCondition_of_rho_eq_X_pow_mul _ 3
  change ofFn 5 ![0, 0, 0, -1, 1] = _
  simp [ofFn_eq_sum_monomial, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial]
  ring

-- The monic quadratic family includes a repeated boundary root and a nonreal exterior pair.
private noncomputable def quadraticStep (a b : ℝ) : LinearMultistepData 2 :=
  linearMultistepMethod 2 (by decide) ![a, b, 1] ![1, 0, 0]
    (by norm_num [Fin.last]) (Or.inr (by norm_num))

private theorem quadraticStep_rho (a b : ℝ) :
    (quadraticStep a b).rho = C a + C b * X + X ^ 2 := by
  change ofFn 3 ![a, b, 1] = _
  simp [ofFn_eq_sum_monomial, Fin.sum_univ_succ, ← C_mul_X_pow_eq_monomial, add_assoc]

-- For rho = (X - 1)^2, the unit root has multiplicity two.
example : ¬ (quadraticStep 1 (-2)).SatisfiesRootCondition := by
  rw [satisfiesRootCondition_iff_derivative, quadraticStep_rho]
  intro h
  have h' := (h 1 (by norm_num [IsRoot])).2 (by simp)
  apply h'
  norm_num [derivative_add, derivative_mul, derivative_X_pow]

-- A double root at zero is allowed: the simplicity restriction is only on the boundary.
example : (quadraticStep 0 0).SatisfiesRootCondition := by
  unfold SatisfiesRootCondition
  rw [quadraticStep_rho]
  simp only [map_zero, zero_mul, zero_add, Polynomial.map_pow, map_X]
  intro z hz
  have hz0 : z = 0 := by simpa [IsRoot] using hz
  simp [hz0]

-- The roots of X² + 4 are nonreal. Testing only the real zeros would miss the root 2i.
example : ¬ (quadraticStep 4 0).SatisfiesRootCondition := by
  unfold SatisfiesRootCondition
  rw [quadraticStep_rho]
  intro h
  have hz : ((C 4 + C 0 * X + X ^ 2 : ℝ[X]).map Complex.ofRealHom).IsRoot
      (2 * Complex.I) := by norm_num [IsRoot, mul_pow, Complex.I_sq]
  have hbound := (h _ hz).1
  norm_num [Complex.norm_mul] at hbound

end MathlibExt.Analysis.Numerical
