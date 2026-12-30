/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.AdjoinRootGcd
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.NormNum

/-!
# Tests for greatest common divisors from Chinese remainder coordinates

* Over `ℚ`, for the modulus `X (X - 1)`: the class of `X` has coordinates `(0, 1)`, so the greatest
  common divisor is `X`, a nontrivial factor. The representative `X ^ 2`, of degree not below that
  of the modulus, gives the same answer.
* For any modulus, the representative `0` gives the modulus itself and `1` gives `1`.
* For the empty family, where the modulus is `1`, the greatest common divisor is `1`.
-/

open Polynomial

namespace MathlibExtTest.RingTheory.Polynomial.AdjoinRootGcd

/-- The factors `X - 0` and `X - 1`. -/
private noncomputable def g (i : Fin 2) : ℚ[X] := X - C (i.val : ℚ)

private theorem g_injective : Function.Injective g := fun i j hij ↦ by
  have h : (i.val : ℚ) = j.val := C_injective (sub_right_injective hij)
  exact Fin.ext (by exact_mod_cast h)

/-- The class of `X` modulo `X (X - 1)` has coordinate zero exactly at the factor `X`. -/
private theorem coordinate_eq_zero_iff (i : Fin 2) :
    AdjoinRoot.prodAlgEquiv g (pairwise_isCoprime_of_monic_of_irreducible
      (fun _ ↦ monic_X_sub_C _) (fun _ ↦ irreducible_X_sub_C _) g_injective)
      (AdjoinRoot.mk _ X) i = 0 ↔ i = 0 := by
  rw [AdjoinRoot.prodAlgEquiv_mk, AdjoinRoot.mk_eq_zero, g, dvd_iff_isRoot, IsRoot, eval_X]
  fin_cases i <;> simp

-- The representative `X`: the greatest common divisor is the factor `X`.
example : normalize (EuclideanDomain.gcd X (∏ i, g i)) = X := by
  classical
  rw [(AdjoinRoot.normalize_gcd_eq_prod_filter_prodAlgEquiv_eq_zero g (fun _ ↦ monic_X_sub_C _)
    (fun _ ↦ irreducible_X_sub_C _) g_injective _ X rfl).1]
  simp only [coordinate_eq_zero_iff]
  simp [Finset.filter_eq', g]

-- It is neither `1` nor the modulus: one coordinate is zero and the other is not.
example : normalize (EuclideanDomain.gcd X (∏ i, g i)) ≠ 1 ∧
    normalize (EuclideanDomain.gcd X (∏ i, g i)) ≠ ∏ i, g i := by
  classical
  refine (AdjoinRoot.normalize_gcd_eq_prod_filter_prodAlgEquiv_eq_zero g (fun _ ↦ monic_X_sub_C _)
    (fun _ ↦ irreducible_X_sub_C _) g_injective _ X rfl).2.2.2.mpr ⟨⟨0, ?_⟩, 1, ?_⟩
  · exact (coordinate_eq_zero_iff 0).mpr rfl
  · exact fun h ↦ one_ne_zero ((coordinate_eq_zero_iff 1).mp h)

-- The representative `X ^ 2` of the same class, which is not reduced, gives the same divisor.
example : normalize (EuclideanDomain.gcd (X ^ 2) (∏ i, g i)) =
    normalize (EuclideanDomain.gcd X (∏ i, g i)) := by
  classical
  have h : AdjoinRoot.mk (∏ i, g i) (X ^ 2) = AdjoinRoot.mk (∏ i, g i) X := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨1, by simp [Fin.prod_univ_two, g]; ring⟩
  rw [(AdjoinRoot.normalize_gcd_eq_prod_filter_prodAlgEquiv_eq_zero g (fun _ ↦ monic_X_sub_C _)
      (fun _ ↦ irreducible_X_sub_C _) g_injective _ (X ^ 2) h).1,
    (AdjoinRoot.normalize_gcd_eq_prod_filter_prodAlgEquiv_eq_zero g (fun _ ↦ monic_X_sub_C _)
      (fun _ ↦ irreducible_X_sub_C _) g_injective _ X rfl).1]

section

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] (f : ι → F[X])
  (hmonic : ∀ i, (f i).Monic) (hirr : ∀ i, Irreducible (f i)) (hinj : Function.Injective f)

include hmonic hirr hinj

-- The representative `0` has only zero coordinates.
example : normalize (EuclideanDomain.gcd 0 (∏ i, f i)) = ∏ i, f i := by
  classical
  exact (AdjoinRoot.normalize_gcd_eq_prod_filter_prodAlgEquiv_eq_zero f hmonic hirr hinj
    _ 0 rfl).2.2.1.mpr fun i ↦ by simp

-- The representative `1` has no zero coordinate.
example : normalize (EuclideanDomain.gcd 1 (∏ i, f i)) = 1 := by
  classical
  refine (AdjoinRoot.normalize_gcd_eq_prod_filter_prodAlgEquiv_eq_zero f hmonic hirr hinj
    _ 1 rfl).2.1.mpr fun i ↦ ?_
  rw [AdjoinRoot.prodAlgEquiv_mk, ne_eq, AdjoinRoot.mk_eq_zero]
  exact fun h ↦ (hirr i).not_isUnit (isUnit_of_dvd_one h)

end

-- The empty family: the modulus is `1`, and so is every greatest common divisor with it.
example (f : Fin 0 → ℚ[X]) (h : ℚ[X]) : normalize (EuclideanDomain.gcd h (∏ i, f i)) = 1 := by
  classical
  exact (AdjoinRoot.normalize_gcd_eq_prod_filter_prodAlgEquiv_eq_zero f (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) _ h rfl).2.1.mpr fun i ↦ i.elim0

end MathlibExtTest.RingTheory.Polynomial.AdjoinRootGcd
