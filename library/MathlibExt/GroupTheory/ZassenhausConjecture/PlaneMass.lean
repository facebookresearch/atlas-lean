/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.EndpointTables
import Mathlib.Tactic.FieldSimp

/-!
# Integer numerators for plane translations

Clearing the square of the field size makes every block coefficient an integer. The resulting
formula uses only line incidence in a plane, not group-ring convolution in the ambient group.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

/-- **Plane translation sum.** For a finite field $K$ and translations $s_i\in K^2$, put
$B(s)=\sum_i e_i[s_i]$, where $e_i$ ranges over the plane projectors in $\mathbb Q[K^2]$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, character idempotents; plane realization here)][eisele-margolis2018zassenhaus]. -/
noncomputable def planeTranslation {K : Type*} [Field K] [Fintype K]
    (s : Option (Option K) → K × K) : MonoidAlgebra ℚ (Multiplicative (K × K)) :=
  ∑ i, planeBlock K i * single (Multiplicative.ofAdd (s i)) 1

/-- **Plane coefficient numerator.** With $q=|K|$, sum an integer weight over all blocks at
$z$. The trivial block contributes $1$. Each line $L_i$ contributes $q-1$ if $z-s_i\in L_i$,
and $-1$ otherwise. This defines $N_s(z)$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, Definition 5.3; plane coefficient formula proved here)][eisele-margolis2018zassenhaus]. -/
def planeNumerator {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (s : Option (Option K) → K × K) (z : K × K) : ℤ :=
  1 + ∑ i : Option K, ((if onSlope i (z - s (some i)) then (Fintype.card K : ℤ) else 0) - 1)

/-- **Clearing the plane denominator.** For $B(s)$ in the rational algebra of a plane of order
$q^2$, its coefficient at $z$ multiplied by $q^2$ equals the integer $N_s(z)$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§5, Definition 5.3; plane coefficient formula proved here)][eisele-margolis2018zassenhaus]. -/
theorem scaled_planeTranslation_coeff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (s : Option (Option K) → K × K) (z : K × K) :
    (Fintype.card K : ℚ) ^ 2 * (planeTranslation s).coeff (Multiplicative.ofAdd z) =
      planeNumerator s z := by
  classical
  have he (i) : (planeBlock K i * single (Multiplicative.ofAdd (s i)) 1).coeff
      (Multiplicative.ofAdd z) = planeCoefficient i (z - s i) := by
    rw [coeff_mul_single_apply, mul_one]
    simpa only [sub_eq_add_neg, ofAdd_add, ofAdd_neg] using coeff_planeBlock i (z - s i)
  let q : ℚ := Fintype.card K
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast Fintype.card_ne_zero (α := K)
  have htriv : q ^ 2 * planeCoefficient none (z - s none) = 1 := by
    change q ^ 2 * (q * q)⁻¹ = 1
    rw [pow_two, mul_inv_cancel₀ (mul_ne_zero hq hq)]
  simp only [planeTranslation, coeff_sum, Finsupp.finsetSum_apply, he, Finset.mul_sum]
  rw [Fintype.sum_option, htriv]
  simp only [planeNumerator, Int.cast_add, Int.cast_one, Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change q ^ 2 * ((if onSlope i (z - s (some i)) then q⁻¹ else 0) - (q * q)⁻¹) = _
  split
  · simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    change q ^ 2 * (q⁻¹ - (q * q)⁻¹) = q - 1
    field_simp
  · simp only [Int.cast_sub, Int.cast_zero, Int.cast_one]
    field_simp
    simp

end MathlibExt.GroupTheory.ZassenhausConjecture
