/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# A constant Pell parameter other than ±1 forces a constant solution

Over a field of characteristic zero, polynomials `X, Y, Z, U, V` with
`X ^ 2 - (a ^ 2 - 1) Y ^ 2 = 1`, `Y - (a - 1) Z = V` and `V U = 1` for a constant `a` other than
`1` and `-1` are all constant.

## Main statements

* `Polynomial.constantPellParameter_eq_C`: the five polynomials are constant.

## Conventions

The polynomials live in `F[X]`, whose indeterminate is the page's `t`; the page's polynomials
`X, Y, Z, U, V` keep their names. A polynomial is constant when it is `C c` for some `c : F`.

## References

* [A. Kanel-Belov, A. Chilikov, I. Ivanov-Pogodaev, S. Malev, E. Plotkin, J.-T. Yu and W. Zhang,
  *Nonstandard Analysis, Deformation Quantization and Some Logical Aspects of (Non)Commutative
  Algebraic Geometry* (Section 3.2.1, Lemma 3.4 and the subsequent case (2),
  p. 26)][kanelbelov2020nonstandard] (not read; unverified)
-/

public section

namespace Polynomial

/-- **A constant Pell parameter other than ±1 forces a constant solution.** Let $F$ be a field of
characteristic zero, let $t$ be an indeterminate over $F$, and let $a \in F$ with $a \ne 1$ and
$a \ne -1$. If $X, Y, Z, U, V \in F[t]$ satisfy $X^2 - (a^2 - 1) Y^2 = 1$, $Y - (a - 1) Z = V$ and
$V U = 1$, then $X$, $Y$, $Z$, $U$ and $V$ are all constant polynomials.

Source: as stated on the repository page *A constant Pell parameter other than ±1 forces a constant
solution* (`undecidable-problems-for-varieties/pell-block-constant-parameter.md` under
`graph/roadmap/AlgebraicGeometry/varieties-and-projective-geometry`), which credits
[A. Kanel-Belov, A. Chilikov, I. Ivanov-Pogodaev, S. Malev, E. Plotkin, J.-T. Yu and W. Zhang,
*Nonstandard Analysis, Deformation Quantization and Some Logical Aspects of (Non)Commutative
Algebraic Geometry* (Section 3.2.1, Lemma 3.4 and the subsequent case (2),
p. 26)][kanelbelov2020nonstandard] (not read; unverified). -/
theorem constantPellParameter_eq_C {F : Type*} [Field F] [CharZero F] {a : F} (ha₁ : a ≠ 1)
    (ha₂ : a ≠ -1) {X Y Z U V : F[X]} (hpell : X ^ 2 - C (a ^ 2 - 1) * Y ^ 2 = 1)
    (hZ : Y - C (a - 1) * Z = V) (hVU : V * U = 1) :
    (∃ x, X = C x) ∧ (∃ y, Y = C y) ∧ (∃ z, Z = C z) ∧ (∃ u, U = C u) ∧ ∃ v, V = C v := by
  have ha₁' : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁
  have hd : a ^ 2 - 1 ≠ 0 := by
    have ha₂' : a + 1 ≠ 0 := fun h => ha₂ (eq_neg_of_add_eq_zero_left h)
    have : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
    rw [this]
    exact mul_ne_zero ha₁' ha₂'
  have hX2 : X ^ 2 = 1 + C (a ^ 2 - 1) * Y ^ 2 := by rw [← hpell]; ring
  -- `Y` is constant: otherwise `a ^ 2 - 1` is a square `s ^ 2` by the leading coefficients, and
  -- `(X - s Y) (X + s Y) = 1` makes both factors, hence `2 s Y`, constant.
  have hY : Y.natDegree = 0 := by
    by_contra hm
    have hY0 : Y ≠ 0 := by rintro rfl; simp at hm
    have hdeg : (C (a ^ 2 - 1) * Y ^ 2).natDegree = 2 * Y.natDegree := by
      rw [natDegree_C_mul hd, natDegree_pow]
    have hlt : (1 : F[X]).natDegree < (C (a ^ 2 - 1) * Y ^ 2).natDegree := by
      rw [natDegree_one, hdeg]
      omega
    have hlc : X.leadingCoeff ^ 2 = (a ^ 2 - 1) * Y.leadingCoeff ^ 2 := by
      rw [← leadingCoeff_pow, hX2, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),
        leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow]
    have hlY : Y.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hY0
    have hlX : X.leadingCoeff ≠ 0 := by
      intro h
      rw [h, zero_pow two_ne_zero] at hlc
      exact mul_ne_zero hd (pow_ne_zero 2 hlY) hlc.symm
    set s := X.leadingCoeff / Y.leadingCoeff with hs
    have hs2 : s ^ 2 = a ^ 2 - 1 := by
      rw [hs, div_pow, hlc]
      field_simp
    have hprod : (X - C s * Y) * (X + C s * Y) = 1 := by
      rw [← hpell, ← hs2, C_pow]
      ring
    have h₁ := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ hprod)
    have h₂ := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ hprod)
    have hdiff : C (2 * s) * Y = (X + C s * Y) - (X - C s * Y) := by
      rw [map_mul, map_ofNat]
      ring
    have h2 : (2 : F) ≠ 0 := by exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0)
    have h2s : (2 : F) * s ≠ 0 := mul_ne_zero h2 (div_ne_zero hlX hlY)
    have : (C (2 * s) * Y).natDegree = 0 := by
      rw [hdiff]
      exact Nat.le_zero.mp ((natDegree_sub_le _ _).trans (by rw [h₁, h₂]; rfl))
    rw [natDegree_C_mul h2s] at this
    exact hm this
  obtain ⟨y, rfl⟩ : ∃ y, Y = C y := ⟨_, eq_C_of_natDegree_eq_zero hY⟩
  have hX : X.natDegree = 0 := by
    have h := congrArg natDegree hX2
    rw [← C_1, ← C_pow, ← C_mul, ← C_add, natDegree_C, natDegree_pow] at h
    omega
  have hV : V.natDegree = 0 := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ hVU)
  have hU : U.natDegree = 0 := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ hVU)
  have hZdeg : Z.natDegree = 0 := by
    have h : C (a - 1) * Z = C y - V := by rw [← hZ]; ring
    have := congrArg natDegree h
    rw [natDegree_C_mul ha₁'] at this
    rw [this]
    exact Nat.le_zero.mp ((natDegree_sub_le _ _).trans (by rw [natDegree_C, hV]; rfl))
  exact ⟨⟨_, eq_C_of_natDegree_eq_zero hX⟩, ⟨y, rfl⟩, ⟨_, eq_C_of_natDegree_eq_zero hZdeg⟩,
    ⟨_, eq_C_of_natDegree_eq_zero hU⟩, ⟨_, eq_C_of_natDegree_eq_zero hV⟩⟩

end Polynomial
