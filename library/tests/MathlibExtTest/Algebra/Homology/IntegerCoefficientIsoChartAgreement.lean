/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.RightDerivedCoefficientIsoZeroUnit
public import MathlibExt.Algebra.Category.ModuleCat.IntegerQuotientDerivedCoefficientClient

import Mathlib.Tactic.NormNum

/-!
# A nonidentity integer coefficient isomorphism in ordinary computing charts

The native restriction functor along the nonflat integer quotient to `ZMod 4`
has an original negation isomorphism. It is an involution, differs from identity
on the free rank-one quotient module, and its ordinary degree-zero computing
chart reads back one as three.

The native coefficient maps and all chosen-resolution coefficient charts have
the same involution. Nonidentity is asserted in degree zero, where canonical
normalization reads the map back faithfully.
-/

@[expose] public noncomputable section

namespace CategoryTheory.IntegerCoefficientIsoChartAgreement

open Limits IntegerQuotientDerivedCoefficientClient

/-- Negation is an original natural isomorphism of the actual integer restriction. -/
def integerNegationIso : integerQuotientRestriction ≅ integerQuotientRestriction where
  hom := -𝟙 integerQuotientRestriction
  inv := -𝟙 integerQuotientRestriction
  hom_inv_id := by
    ext M x
    change -(-x) = x
    exact neg_neg x
  inv_hom_id := by
    ext M x
    change -(-x) = x
    exact neg_neg x

@[simp]
theorem integerNegationIso_hom_app_apply (M : ModuleCat.{0} (ZMod 4)) (x : M) :
    (integerNegationIso.hom.app M).hom x = -x := rfl

@[simp]
theorem integerNegationIso_inv_app_apply (M : ModuleCat.{0} (ZMod 4)) (x : M) :
    (integerNegationIso.inv.app M).hom x = -x := rfl

/-- The original coefficient isomorphism is an involution before deriving any map. -/
theorem integerNegationIso_trans_self :
    integerNegationIso ≪≫ integerNegationIso = Iso.refl integerQuotientRestriction := by
  apply Iso.ext
  exact integerNegationIso.hom_inv_id

/-- The free quotient module distinguishes the original map from identity. -/
theorem integerNegationIso_free_hom_ne_id :
    integerNegationIso.hom.app (ModuleCat.of (ZMod 4) (ZMod 4)) ≠
      𝟙 (integerQuotientRestriction.obj (ModuleCat.of (ZMod 4) (ZMod 4))) := by
  intro h
  have hone := congrArg (fun f => f.hom (1 : ZMod 4)) h
  change -(1 : ZMod 4) = 1 at hone
  norm_num at hone

/-- Canonical degree zero detects nonidentity of the original coefficient map. -/
theorem integerNegationIso_free_rightDerived_zero_ne_id :
    (integerNegationIso.hom.rightDerived 0).app (ModuleCat.of (ZMod 4) (ZMod 4)) ≠
      𝟙 ((integerQuotientRestriction.rightDerived 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4))) := by
  intro h
  let M := ModuleCat.of (ZMod 4) (ZMod 4)
  have hid : ((𝟙 integerQuotientRestriction).rightDerived 0).app M =
      𝟙 ((integerQuotientRestriction.rightDerived 0).obj M) :=
    congrArg (fun α => α.app M) (NatTrans.rightDerived_id integerQuotientRestriction 0)
  have hcoeff : (integerNegationIso.hom.rightDerived 0).app M =
      ((𝟙 integerQuotientRestriction).rightDerived 0).app M := h.trans hid.symm
  have horiginal := (NatTrans.ordinaryZeroCoefficient_app_eq_iff
    integerNegationIso.hom (𝟙 integerQuotientRestriction) M).mp hcoeff
  exact integerNegationIso_free_hom_ne_id horiginal

/-- Every actual resolution chart has that same nonidentity degree-zero hom. -/
theorem integerNegationIso_free_chart_zero_ne_id
    (I : InjectiveResolution (ModuleCat.of (ZMod 4) (ZMod 4))) :
    (Functor.rightDerivedCoefficientIso integerNegationIso I 0).hom ≠
      𝟙 ((integerQuotientRestriction.rightDerived 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4))) := by
  rw [Functor.rightDerivedCoefficientIso_hom_eq_rightDerived_app]
  exact integerNegationIso_free_rightDerived_zero_ne_id

/-- The original involution remains an involution through any two resolution charts. -/
theorem integerNegationIso_chart_involution
    (M : ModuleCat.{0} (ZMod 4)) (I J : InjectiveResolution M) (p : ℕ) :
    Functor.rightDerivedCoefficientIso integerNegationIso I p ≪≫
        Functor.rightDerivedCoefficientIso integerNegationIso J p =
      Iso.refl ((integerQuotientRestriction.rightDerived p).obj M) := by
  rw [← Functor.rightDerivedCoefficientIso_trans integerNegationIso integerNegationIso I J p,
    integerNegationIso_trans_self, Functor.rightDerivedCoefficientIso_refl]

/-- The native map and the provider chart agree for this actual nonidentity coefficient. -/
theorem integerNegationIso_chart_hom_native
    (M : ModuleCat.{0} (ZMod 4)) (I : InjectiveResolution M) (p : ℕ) :
    (Functor.rightDerivedCoefficientIso integerNegationIso I p).hom =
      (integerNegationIso.hom.rightDerived p).app M :=
  Functor.rightDerivedCoefficientIso_hom_eq_rightDerived_app integerNegationIso I p

/-- The native inverse is the inverse of the same original involution chart. -/
theorem integerNegationIso_chart_inv_native
    (M : ModuleCat.{0} (ZMod 4)) (I : InjectiveResolution M) (p : ℕ) :
    (Functor.rightDerivedCoefficientIso integerNegationIso I p).inv =
      (integerNegationIso.inv.rightDerived p).app M :=
  Functor.rightDerivedCoefficientIso_inv_eq_rightDerived_app integerNegationIso I p

/-- Canonical normalization reads back the actual original negation hom. -/
theorem integerNegationIso_zero_readback
    (M : ModuleCat.{0} (ZMod 4)) (I : InjectiveResolution M) :
    integerQuotientRestriction.rightDerivedZeroIsoSelf.inv.app M ≫
        (Functor.rightDerivedCoefficientIso integerNegationIso I 0).hom ≫
          integerQuotientRestriction.rightDerivedZeroIsoSelf.hom.app M =
      integerNegationIso.hom.app M :=
  Functor.rightDerivedCoefficientIso_zero_readback_hom integerNegationIso I

/-- The normalized degree-zero chart sends one to three on the free quotient module. -/
theorem integerNegationIso_zero_readback_one
    (I : InjectiveResolution (ModuleCat.of (ZMod 4) (ZMod 4))) :
    (integerQuotientRestriction.rightDerivedZeroIsoSelf.inv.app
        (ModuleCat.of (ZMod 4) (ZMod 4)) ≫
      (Functor.rightDerivedCoefficientIso integerNegationIso I 0).hom ≫
        integerQuotientRestriction.rightDerivedZeroIsoSelf.hom.app
          (ModuleCat.of (ZMod 4) (ZMod 4))).hom (1 : ZMod 4) = (3 : ZMod 4) := by
  rw [integerNegationIso_zero_readback]
  change -(1 : ZMod 4) = 3
  norm_num

/-- On the actual model, the coefficient complex hom is negation in each degree. -/
theorem integerNegationIso_complex_hom
    (M : ModuleCat.{0} (ZMod 4)) (I : InjectiveResolution M) :
    (Functor.coefficientComplexIso integerNegationIso I.cocomplex).hom =
      -𝟙 ((integerQuotientRestriction.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex) := by
  ext p
  rfl

/-- The model chart computes native negation, without any flatness premise. -/
@[reassoc]
theorem integerNegationIso_chart_comp_model_hom
    (M : ModuleCat.{0} (ZMod 4)) (I : InjectiveResolution M) (p : ℕ) :
    (Functor.rightDerivedCoefficientIso integerNegationIso I p).hom ≫
        (I.isoRightDerivedObj integerQuotientRestriction p).hom =
      (I.isoRightDerivedObj integerQuotientRestriction p).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) p).map
          (-𝟙 ((integerQuotientRestriction.mapHomologicalComplex (ComplexShape.up ℕ)).obj
            I.cocomplex)) := by
  rw [← integerNegationIso_complex_hom]
  exact Functor.rightDerivedCoefficientIso_hom_comp_model_hom integerNegationIso I p

end CategoryTheory.IntegerCoefficientIsoChartAgreement
