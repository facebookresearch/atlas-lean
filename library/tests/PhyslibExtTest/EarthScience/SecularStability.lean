/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import PhyslibExt.EarthScience.SecularStability

/-!
# Checks for linear secular stability

The tests check the uniform inclination mode and the couplings of two unequal planets.

## i. Overview

The diagonal entry of each inclination row cancels the off-diagonal sum.
For the two-planet example, the mean motions satisfy Kepler's relation exactly.

## ii. Key results

The inclination matrix annihilates the all-ones vector. In the example, multiplying
the first and second rows by 198 and 140 gives equal off-diagonal entries in each matrix.
For an initially circular outer orbit, its weighted squared eccentricity stays bounded
by the initial contribution of the inner planet.

## iii. Table of contents

- A. Uniform inclination
- B. Two planets with distinct semi-major axes
- C. An initially circular outer orbit

## iv. References

- `PhyslibExt.EarthScience.SecularStability` and its coefficient definitions.
-/

open Matrix PhyslibExt.EarthScience.SecularStability
open WantedExt.EarthScience.SecularResonantOrbitalStabilityWanted

/-! ## A. Uniform inclination -/

example {N : ℕ} (M : ℝ) (m a n : Fin N → ℝ) :
    secularB M m a n *ᵥ (fun _ => 1) = 0 := by
  funext j
  have h : ∑ i ∈ Finset.univ.erase j, secularB M m a n j i = secularA M m a n j j := by
    rw [secularA, ite_eq_left rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [secularB, ite_eq_right (Finset.mem_erase.mp hi).1.symm]
    simp only [mul_assoc]
  simp only [mulVec_apply_eq_sum, mul_one, Pi.zero_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), h]
  simp [secularB]

/-! ## B. Two planets with distinct semi-major axes -/

example :
    let m : Fin 2 → ℝ := ![2, 1]
    let a : Fin 2 → ℝ := ![1, 2]
    let n : Fin 2 → ℝ := ![99, 35]
    198 * secularA 9799 m a n 0 1 = 140 * secularA 9799 m a n 1 0 ∧
    198 * secularB 9799 m a n 0 1 = 140 * secularB 9799 m a n 1 0 := by
  intro m a n
  have h := lagrange_laplace_secular_stability 1 9799 m a n (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num [m])
    (by intro i; fin_cases i <;> norm_num [a])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [a])
    (by intro i; fin_cases i <;> norm_num [n])
    (by intro i; fin_cases i <;> norm_num [n, a, m])
  have h₀ : secularLambda m a n 0 = 198 := by norm_num [secularLambda, m, a, n]
  have h₁ : secularLambda m a n 1 = 140 := by norm_num [secularLambda, m, a, n]
  simpa only [diagonal_mul, h₀, h₁] using And.intro (h.1.apply 1 0) (h.2.1.apply 1 0)

/-! ## C. An initially circular outer orbit -/

example :
    let m : Fin 2 → ℝ := ![2, 1]
    let a : Fin 2 → ℝ := ![1, 2]
    let n : Fin 2 → ℝ := ![99, 35]
    ∀ h k : ℝ → Fin 2 → ℝ,
    (∀ t, HasDerivAt h (secularA 9799 m a n *ᵥ k t) t) →
    (∀ t, HasDerivAt k (-(secularA 9799 m a n *ᵥ h t)) t) →
    h 0 1 = 0 → k 0 1 = 0 → ∀ t,
      140 * (h t 1 ^ 2 + k t 1 ^ 2) ≤ 198 * (h 0 0 ^ 2 + k 0 0 ^ 2) := by
  intro m a n
  have hs := lagrange_laplace_secular_stability 1 9799 m a n (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num [m])
    (by intro i; fin_cases i <;> norm_num [a])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [a])
    (by intro i; fin_cases i <;> norm_num [n])
    (by intro i; fin_cases i <;> norm_num [n, a, m])
  have h₀ : secularLambda m a n 0 = 198 := by norm_num [secularLambda, m, a, n]
  have h₁ : secularLambda m a n 1 = 140 := by norm_num [secularLambda, m, a, n]
  intro h k hh hk hinit kinit t
  have hbound := (hs.2.2.2.2 h k (fun _ => 0) (fun _ => 0) hh hk
    (fun u => by simpa using hasDerivAt_const u (0 : Fin 2 → ℝ))
    (fun u => by simpa using hasDerivAt_const u (0 : Fin 2 → ℝ)) t).2.2 1
  apply (le_inv_mul_iff₀ (by norm_num : (0 : ℝ) < 140)).mp
  simpa [Fin.sum_univ_two, h₀, h₁, hinit, kinit] using hbound.1
