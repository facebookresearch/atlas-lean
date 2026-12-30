/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.PrincipalDivisor

/-!
# Local and global tests for principal divisors

On a smooth proper integral curve over a field, test a nonzero rational function and its
inverse, and the unique exponent that works for every generator of the maximal ideal at
a closed point. On a smooth geometrically integral curve with a closed embedding
into projective space over a perfect field, test the empty support of the constant one.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts
open MathlibExt.AlgebraicGeometry.ProjectiveSpace

universe u

variable {k : Type u} [field : Field k] {C : Over (Spec (.of k))}

section Proper

variable [proper : IsProper C.hom] [smooth : SmoothOfRelativeDimension 1 C.hom]
  [integral : IsIntegral C.left] (f : C.left.functionFieldˣ) {x : C.left}

example : principalDivisor f⁻¹ = -principalDivisor f := by
  apply eq_neg_of_add_eq_zero_right
  rw [← principalDivisor_mul, mul_inv_cancel]
  apply Subtype.ext
  exact Function.locallyFinsuppWithin.ext fun x => congrFun Scheme.ord_one x

example (hx : IsClosed {x}) :
    ∃! a : ℤ, ∀ t : C.left.presheaf.stalk x, maximalIdeal (C.left.presheaf.stalk x) =
      Ideal.span {t} → ∃ u : (C.left.presheaf.stalk x)ˣ,
        algebraMap (C.left.presheaf.stalk x) C.left.functionField u.val =
          (algebraMap (C.left.presheaf.stalk x) C.left.functionField t) ^ (-a) * f.val := by
  refine ⟨(principalDivisor f).val x, fun t ht => (ord_eq_iff_uniformizer f hx ht _).mp rfl, ?_⟩
  intro a ha
  have := closedPointDVR (C := C) hx
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (C.left.presheaf.stalk x)
  exact ((ord_eq_iff_uniformizer f hx ht.maximalIdeal_eq a).mpr (ha t ht.maximalIdeal_eq)).symm

example (hx : IsClosed {x}) :
    (¬ ∃ a, algebraMap (C.left.presheaf.stalk x) C.left.functionField a = f.val) ↔
      ∃ b ∈ maximalIdeal (C.left.presheaf.stalk x),
        algebraMap (C.left.presheaf.stalk x) C.left.functionField b = (f⁻¹).val := by
  rw [← ord_neg_iff_pole_at f hx, ← ord_pos_iff_zero_at f⁻¹ hx, Units.val_inv_eq_inv_val,
    Scheme.ord_inv, neg_pos]

end Proper

example [perfect : PerfectField k] [smooth : SmoothOfRelativeDimension 1 C.hom]
    [geometric : GeometricallyIntegral C.hom] {n : ℕ} (i : C ⟶ projectiveSpace k n)
    [closed : IsClosedImmersion i.left] :
    let _ : IsProper C.hom := isProper_of_projectiveSpace_immersion i
    let _ : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
    principalDivisor (1 : C.left.functionFieldˣ) = 0 := by
  intro proper integral
  obtain ⟨S, hS, _, h⟩ := principalDivisor_eq_sum i 1
  have h0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x => by simp [hS]
  apply Subtype.ext
  rw [h, h0, Finset.sum_empty]
  rfl
