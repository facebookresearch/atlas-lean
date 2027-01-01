/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.QuadraticForm.ValuationRing
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.LaurentSeries

/-!
# Tests for quadratic forms over valuation rings

The criterion is applied to sums of two squares of Laurent series and to forms of rank zero.
Examples over the `p`-adic integers show that the matrix has to be symmetric, that its determinant
has to be a unit and that `2` has to be a unit.
-/

open Matrix PowerSeries LaurentSeries

/-- Over a field in which `2 ≠ 0`, a power series is a sum of two squares of power series if and
only if it is a sum of two squares of Laurent series. -/
example {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (f : k⟦X⟧) :
    (∃ x : Fin 2 → k⟦X⟧, x 0 ^ 2 + x 1 ^ 2 = f) ↔
      ∃ x : Fin 2 → k⸨X⸩, x 0 ^ 2 + x 1 ^ 2 = algebraMap k⟦X⟧ k⸨X⸩ f := by
  have h2' : IsUnit (2 : k⟦X⟧) := by
    simpa only [map_ofNat] using (IsUnit.mk0 (2 : k) h2).map (PowerSeries.C (R := k))
  simpa [dotProduct, sq] using ValuationRing.exists_dotProduct_mulVec_eq_iff k⸨X⸩ h2'
    (M := (1 : Matrix (Fin 2) (Fin 2) k⟦X⟧)) isSymm_one (by simp) f

/-- The rank may be zero. -/
example {A K : Type*} [CommRing A] [IsDomain A] [ValuationRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] (h2 : IsUnit (2 : A)) (M : Matrix (Fin 0) (Fin 0) A) (a : A) :
    (∃ x : Fin 0 → A, x ⬝ᵥ M *ᵥ x = a) ↔
      ∃ x : Fin 0 → K, x ⬝ᵥ M.map (algebraMap A K) *ᵥ x = algebraMap A K a :=
  ValuationRing.exists_dotProduct_mulVec_eq_iff K h2 (Subsingleton.elim _ _) (by simp) a

/-- A form of rank zero has only the value `0`. -/
example {A : Type*} [CommRing A] (M : Matrix (Fin 0) (Fin 0) A) (a : A) :
    (∃ x : Fin 0 → A, x ⬝ᵥ M *ᵥ x = a) ↔ a = 0 := by
  simp [eq_comm]

/-- The determinant has to be a unit: the form `9 x²` represents `1` over `ℚ_[3]`, but not over
`ℤ_[3]`. -/
example :
    (¬∃ x : Fin 1 → ℤ_[3], x ⬝ᵥ !![(9 : ℤ_[3])] *ᵥ x = 1) ∧
      ∃ x : Fin 1 → ℚ_[3], x ⬝ᵥ !![(9 : ℤ_[3])].map (algebraMap ℤ_[3] ℚ_[3]) *ᵥ x =
        algebraMap ℤ_[3] ℚ_[3] 1 := by
  refine ⟨fun ⟨x, hx⟩ => PadicInt.prime_p.not_isUnit (p := 3) (.of_mul_eq_one (3 * x 0 ^ 2) ?_),
    fun _ => 1 / 3, ?_⟩
  · simp [dotProduct, mulVec] at hx
    push_cast
    linear_combination hx
  · norm_num [dotProduct, mulVec, map_ofNat, -PadicInt.algebraMap_apply]

/-- The matrix has to be symmetric: the matrix below has determinant `1`, and its form is `9 x²`. -/
example :
    (¬∃ x : Fin 2 → ℤ_[3], x ⬝ᵥ !![(9 : ℤ_[3]), 1; -1, 0] *ᵥ x = 1) ∧
      ∃ x : Fin 2 → ℚ_[3], x ⬝ᵥ !![(9 : ℤ_[3]), 1; -1, 0].map (algebraMap ℤ_[3] ℚ_[3]) *ᵥ x =
        algebraMap ℤ_[3] ℚ_[3] 1 := by
  refine ⟨fun ⟨x, hx⟩ => PadicInt.prime_p.not_isUnit (p := 3) (.of_mul_eq_one (3 * x 0 ^ 2) ?_),
    ![1 / 3, 0], ?_⟩
  · simp [dotProduct, mulVec] at hx
    push_cast
    linear_combination hx
  · norm_num [dotProduct, mulVec, map_ofNat, -PadicInt.algebraMap_apply]

/-- The element `2` has to be a unit: the form `2 x y`, whose matrix has determinant `-1`,
represents `1` over `ℚ_[2]`, but not over `ℤ_[2]`. -/
example :
    (¬∃ x : Fin 2 → ℤ_[2], x ⬝ᵥ !![(0 : ℤ_[2]), 1; 1, 0] *ᵥ x = 1) ∧
      ∃ x : Fin 2 → ℚ_[2], x ⬝ᵥ !![(0 : ℤ_[2]), 1; 1, 0].map (algebraMap ℤ_[2] ℚ_[2]) *ᵥ x =
        algebraMap ℤ_[2] ℚ_[2] 1 := by
  refine ⟨fun ⟨x, hx⟩ => PadicInt.prime_p.not_isUnit (p := 2) (.of_mul_eq_one (x 0 * x 1) ?_),
    ![1, 1 / 2], ?_⟩
  · simp [dotProduct, mulVec] at hx
    push_cast
    linear_combination hx
  · norm_num [dotProduct, mulVec]
