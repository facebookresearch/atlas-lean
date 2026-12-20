/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.OrdinaryCoefficientHomotopyEquivalence
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Native scalar-unit coefficient inverses

The native unit action on isomorphisms turns an integer unit into an
actual natural automorphism of the identity functor. Its components act
on ordinary cocycles by original scalar coefficient maps.

The inverse coefficient map recovers the cocycle itself and an actual
coboundary primitive. Class equality is therefore reflected without
K-injectivity, K-projectivity, fullness or exactness assumptions.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P J : CochainComplex C ℤ} {n : ℤ}

/-- The native scalar natural isomorphism acts on each original object by that unit. -/
lemma scalar_naturalIso_hom_app (a : ℤˣ) (X : C) :
    (a • Iso.refl (𝟭 C)).hom.app X = a • 𝟙 X := by
  simp only [Preadditive.smul_iso_hom, Iso.refl_hom,
    NatTrans.app_units_zsmul, NatTrans.id_app]

/-- Its native inverse component is the original inverse-unit coefficient map. -/
lemma scalar_naturalIso_inv_app (a : ℤˣ) (X : C) :
    (a • Iso.refl (𝟭 C)).inv.app X = a⁻¹ • 𝟙 X := by
  simp only [Preadditive.smul_iso_inv, Iso.refl_inv,
    NatTrans.app_units_zsmul, NatTrans.id_app]

/-- Applying the native natural transformation to a complex retains each scalar component. -/
lemma scalar_natural_coefficient_complex_component (a : ℤˣ) (i : ℤ) :
    (((a • Iso.refl (𝟭 C)).hom.mapHomologicalComplex (.up ℤ)).app J).f i =
      a • 𝟙 (J.X i) := by
  change (a • Iso.refl (𝟭 C)).hom.app (J.X i) = _
  exact scalar_naturalIso_hom_app a (J.X i)

private lemma postcomp_comp (z : Cocycle P J n) (f g : J ⟶ J) :
    (z.postcomp f).postcomp g = z.postcomp (f ≫ g) := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  simp only [Cocycle.postcomp_coe, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    HomologicalComplex.comp_f, assoc]

private lemma postcomp_id (z : Cocycle P J n) : z.postcomp (𝟙 J) = z := by
  apply Subtype.ext
  exact Cochain.comp_id _

/-- The native inverse scalar coefficient returns the original cocycle, not just its class. -/
lemma scalar_cocycle_coefficient_inverse (a : ℤˣ) (z : Cocycle P J n) :
    (z.postcomp (a • 𝟙 J)).postcomp (a⁻¹ • 𝟙 J) = z := by
  let e : J ≅ J := a • Iso.refl J
  have h : (z.postcomp e.hom).postcomp e.inv = z := by
    rw [postcomp_comp, e.hom_inv_id, postcomp_id]
  simpa only [e, Preadditive.smul_iso_hom, Preadditive.smul_iso_inv,
    Iso.refl_hom, Iso.refl_inv] using h

/-- An actual scalar-unit coefficient reflects equality of ordinary cocycle classes. -/
lemma scalar_coefficient_class_eq_iff (a : ℤˣ) (z z' : Cocycle P J n) :
    CohomologyClass.mk (z.postcomp (a • 𝟙 J)) =
        CohomologyClass.mk (z'.postcomp (a • 𝟙 J)) ↔
      CohomologyClass.mk z = CohomologyClass.mk z' := by
  constructor
  · intro h
    have hi := CohomologyClass.postcomp_class_eq_of_class_eq _ _ (a⁻¹ • 𝟙 J) h
    simpa only [scalar_cocycle_coefficient_inverse] using hi
  · exact CohomologyClass.postcomp_class_eq_of_class_eq z z' (a • 𝟙 J)

/-- The inverse scalar coefficient gives an explicit inverse for every actual primitive. -/
lemma scalar_coefficient_primitive_inverse (a : ℤˣ) (z z' : Cocycle P J n)
    (b : Cochain P J (n - 1))
    (hb : δ (n - 1) n b = (z.postcomp (a • 𝟙 J) - z'.postcomp (a • 𝟙 J) : Cochain P J n)) :
    δ (n - 1) n (b.comp (Cochain.ofHom (a⁻¹ • 𝟙 J)) (add_zero (n - 1))) =
      (z - z' : Cochain P J n) := by
  rw [δ_comp_ofHom, hb, Cochain.sub_comp]
  change ((z.postcomp (a • 𝟙 J)).postcomp (a⁻¹ • 𝟙 J) -
    (z'.postcomp (a • 𝟙 J)).postcomp (a⁻¹ • 𝟙 J) : Cochain P J n) = _
  rw [scalar_cocycle_coefficient_inverse, scalar_cocycle_coefficient_inverse]

end CochainComplex.HomComplex
