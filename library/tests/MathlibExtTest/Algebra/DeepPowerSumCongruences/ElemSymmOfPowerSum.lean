/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DeepPowerSumCongruences.ElemSymmOfPowerSum
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.IntervalCases

/-! # A nonzero congruence of quadratic polynomials over `ℚ[X]` -/

open Polynomial MetaMathlibExt

-- Check the full statement, including the prime-to-p unit assumption, by definitional equality.
example : ∀ {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsAddTorsionFree A],
    (∀ n : ℕ, ¬ p ∣ n → IsUnit (n : A)) → ∀ {I : Ideal A}, IsDividedPowerIdeal I →
    ∀ {P Q : A[X]}, P.Monic → Q.Monic → ∀ {N : ℕ},
    (∀ n, 1 ≤ n → n ≤ N → ∃ c ∈ I, polyPowerSum P n - polyPowerSum Q n = (n : A) * c) →
    ∀ n, 1 ≤ n → n ≤ N → polyElemSymm P n - polyElemSymm Q n ∈ I :=
  @MetaMathlibExt.polyElemSymm_sub_mem_of_polyPowerSum_sub_mem

private noncomputable abbrev quad : (ℚ[X])[X] := X ^ 2 + C X
private noncomputable abbrev square : (ℚ[X])[X] := X ^ 2

-- For Y² + X and Y², the second power sums differ by -2X, but the second
-- elementary symmetric functions differ by X, a nonzero member of the proper ideal (X).
example : polyElemSymm quad 2 - polyElemSymm square 2 ∈ Ideal.span {(X : ℚ[X])} ∧
    polyElemSymm quad 2 - polyElemSymm square 2 ≠ 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I : Ideal ℚ[X] := Ideal.span {X}
  have hx : (X : ℚ[X]) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have unit (k : ℕ) (hk : k ≠ 0) : IsUnit (k : ℚ[X]) := by
    have h : IsUnit (k : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hk)
    simpa only [map_natCast] using h.map (C : ℚ →+* ℚ[X])
  have hI : IsDividedPowerIdeal I := by
    intro a ha k hk
    obtain ⟨u, hu⟩ := unit k.factorial (Nat.factorial_ne_zero _)
    refine ⟨↑u⁻¹ * a ^ k, I.mul_mem_left _ (I.pow_mem_of_mem ha k hk), ?_⟩
    rw [← hu, u.mul_inv_cancel_left]
  have hdeg : quad.natDegree = 2 := by
    have hlt : (C (X : ℚ[X])).natDegree < ((X : (ℚ[X])[X]) ^ 2).natDegree := by simp
    rw [quad, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hsq : square.natDegree = 2 := natDegree_X_pow _
  have hquad : quad.Monic := by
    change quad.coeff quad.natDegree = 1
    rw [hdeg]
    simp [quad, coeff_X_pow]
  have h1 : polyElemSymm quad 1 = 0 := by
    rw [polyElemSymm, hdeg]
    norm_num [quad, coeff_X_pow, coeff_C]
  have h2 : polyElemSymm quad 2 = X := by
    rw [polyElemSymm, hdeg]
    norm_num [quad, coeff_X_pow, coeff_C]
  have s1 : polyElemSymm square 1 = 0 := by
    rw [polyElemSymm, hsq]
    norm_num [square, coeff_X_pow]
  have s2 : polyElemSymm square 2 = 0 := by
    rw [polyElemSymm, hsq]
    norm_num [square, coeff_X_pow]
  refine ⟨?_, by simp [h2, s2]⟩
  refine polyElemSymm_sub_mem_of_polyPowerSum_sub_mem (p := 2) (N := 2)
    (hA := fun n hn => unit n (by rintro rfl; exact hn (dvd_zero _)))
    hI hquad (monic_X_pow 2) ?_ 2 (by decide) le_rfl
  intro n hn hn'
  interval_cases n
  · refine ⟨0, I.zero_mem, ?_⟩
    rw [polyPowerSum_succ quad 0, polyPowerSum_succ square 0]
    simp [h1, s1]
  · refine ⟨-X, I.neg_mem hx, ?_⟩
    rw [polyPowerSum_succ quad 1, polyPowerSum_succ square 1]
    norm_num [Fin.sum_univ_one, h1, s1, h2, s2]
