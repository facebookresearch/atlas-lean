/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointsPermEGFQIterateDerivative

/-!
# Tests of the generating function of s-fixed-points permutations

The theorem is instantiated with the circular-permutation series as the logarithm, at two
distinguished points with `x = 2` and `q = 3`. The case without distinguished points gives the
generating function of permutations without fixed points, and the constant coefficient gives the
weighted count of `s`-fixed-points permutations of `s` points.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorem 59.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace AssociatedStirlingEulerianFixedPointsPermEGFQIterateDerivative

open MetaMathlibExt

/-- The circular-permutation series has zero constant term. -/
theorem circular_constantCoeff (x : ℚ) :
    PowerSeries.constantCoeff
      (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_permExcedanceCycleEGF]
  simp

/-- Two distinguished points, `x = 2`, `q = 3`, with the circular series as the logarithm. -/
example :
    (PowerSeries.derivative (R := ℚ))^[2]
        (permExcedanceCycleEGF
          (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < 2) ∧ FirstPointsInDistinctCycles 2 n σ)
          (2 : ℚ) 3) =
      PowerSeries.C ((3 : ℚ) ^ 2) *
        (permExcedanceCycleEGF (fun _ _ => True) (2 : ℚ) 1 *
          PowerSeries.subst (PowerSeries.C ((2 : ℚ) - 1) * PowerSeries.X)
            (PowerSeries.exp ℚ)) ^ 2 *
        PowerSeries.subst (PowerSeries.C (3 : ℚ) *
          permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) (2 : ℚ) 1)
          (PowerSeries.exp ℚ) *
        PowerSeries.subst (-(PowerSeries.C (3 : ℚ) * PowerSeries.X)) (PowerSeries.exp ℚ) :=
  fixedPointsPermEGF_q_iterate_derivative 2 3 2 _ (circular_constantCoeff 2)
    (exp_circularPermEGF_eq_permEGF 2)

/-- With no distinguished points the series counts permutations without fixed points. -/
example (x q : ℚ) (L : PowerSeries ℚ) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    permExcedanceCycleEGF
        (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < 0) ∧ FirstPointsInDistinctCycles 0 n σ)
        x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp ℚ) *
        PowerSeries.subst (-(PowerSeries.C q * PowerSeries.X)) (PowerSeries.exp ℚ) := by
  simpa using fixedPointsPermEGF_q_iterate_derivative x q 0 L hL0 hL

private theorem constantCoeff_exp_subst {F : PowerSeries ℚ}
    (hF : PowerSeries.constantCoeff F = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst F (PowerSeries.exp ℚ)) = 1 := by
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF,
    PowerSeries.constantCoeff_exp, map_one]

/-- The `s`-fixed-points permutations of `s` points have total weight `q ^ s`. -/
theorem weight_eq (x q : ℚ) (s : ℕ) :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin s) => (∀ i : Fin s, σ i = i → (i : ℕ) < s) ∧
          FirstPointsInDistinctCycles s s σ),
      x ^ excedanceCount s σ * q ^ cycleQuotientCount σ = q ^ s := by
  have h := congrArg PowerSeries.constantCoeff
    (fixedPointsPermEGF_q_iterate_derivative x q s _ (circular_constantCoeff x)
      (exp_circularPermEGF_eq_permEGF x))
  have hA : PowerSeries.constantCoeff (permExcedanceCycleEGF (fun _ _ => True) x 1) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact coeff_zero_permExcedanceCycleEGF_true x 1
  have h1 : PowerSeries.constantCoeff (PowerSeries.C (x - 1) * PowerSeries.X) = 0 := by simp
  have h2 : PowerSeries.constantCoeff (PowerSeries.C q *
      permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1) = 0 := by
    simp [circular_constantCoeff]
  have h3 : PowerSeries.constantCoeff (-(PowerSeries.C q * PowerSeries.X)) = 0 := by simp
  rw [PowerSeries.constantCoeff_iterate_derivative, coeff_permExcedanceCycleEGF] at h
  simp only [map_mul, map_pow, PowerSeries.constantCoeff_C, hA, constantCoeff_exp_subst h1,
    constantCoeff_exp_subst h2, constantCoeff_exp_subst h3, mul_one, one_pow] at h
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h
  exact h

/-- On two points only the identity qualifies, with weight `3 ^ 2`. -/
example :
    ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin 2) => (∀ i : Fin 2, σ i = i → (i : ℕ) < 2) ∧
          FirstPointsInDistinctCycles 2 2 σ),
      (2 : ℚ) ^ excedanceCount 2 σ * 3 ^ cycleQuotientCount σ = 9 := by
  rw [weight_eq]
  norm_num

end AssociatedStirlingEulerianFixedPointsPermEGFQIterateDerivative

end MathlibExtTest.Combinatorics.Enumerative
