/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Comparing a chosen bounded-below injective complex model

A quasi-isomorphism from a bounded-below complex to a bounded-below complex of
injective objects identifies the canonical derived value with the termwise value
of that model. The comparison is built from the actual localized map and the
inverse native derived unit at the injective complex. Agreement of the models is
a conclusion, not an input isomorphism. No upper bound on either complex is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]
variable {K : CochainComplex.Plus C} (I : CochainComplex.Plus (InjectiveObject C))
variable (q : K ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj I)
variable (hq : CochainComplex.Plus.quasiIso C q)

/-- The native derived unit computes the value on the chosen injective complex.

Its inverse identifies \(R^+F(I)\) with the localized termwise complex \(F(I)\). -/
abbrev injectiveComplexDerivedUnitIso :
    DerivedCategory.Plus.Q.obj
      (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)) ≅
      F.rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)) :=
  asIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj I))

/-- A chosen injective model gives the actual complex-level comparison with the canonical value.

The comparison is \(R^+F(Q(q))\) followed by the inverse native unit at \(I\).
It is an isomorphism because \(q\) is a quasi-isomorphism and \(I\) has
injective terms, not because model agreement is assumed. -/
def boundedInjectiveModelIso :
    F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
      DerivedCategory.Plus.Q.obj
        (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)) := by
  haveI : IsIso (DerivedCategory.Plus.Q.map q) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) q hq
  exact F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map q)) ≪≫
    (F.injectiveComplexDerivedUnitIso I).symm

/-- The original termwise map into the chosen model equals the canonical unit and comparison.

The equation is \(\eta_Kc_q=Q(F(q))\), so the comparison retains the actual
map from termwise \(F(K)\) instead of merely identifying the resulting objects. -/
@[reassoc]
theorem boundedInjectiveModelIso_unit :
    F.rightDerivedFunctorPlusUnit.app K ≫ (F.boundedInjectiveModelIso I q hq).hom =
      (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map q := by
  haveI : IsIso (DerivedCategory.Plus.Q.map q) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) q hq
  dsimp only [boundedInjectiveModelIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← F.rightDerivedFunctorPlusUnit.naturality q,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {L : CochainComplex.Plus C}
variable (J : CochainComplex.Plus (InjectiveObject C))
variable (r : L ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj J)
variable (hr : CochainComplex.Plus.quasiIso C r)

/-- A commuting map of chosen injective models gives naturality of the complex comparison.

For \(f:K\to L\) and \(g:I\to J\) with \(qg=fr\), the equation is
\(R^+F(f)c_r=c_qQ(F(g))\). Only the original cochain square is required. -/
@[reassoc]
theorem boundedInjectiveModelIso_naturality (f : K ⟶ L)
    (g : (InjectiveObject.ι C).mapCochainComplexPlus.obj I ⟶
      (InjectiveObject.ι C).mapCochainComplexPlus.obj J)
    (h : q ≫ g = f ≫ r) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f) ≫
        (F.boundedInjectiveModelIso J r hr).hom =
      (F.boundedInjectiveModelIso I q hq).hom ≫
        (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map g := by
  haveI : IsIso (DerivedCategory.Plus.Q.map q) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) q hq
  haveI : IsIso (DerivedCategory.Plus.Q.map r) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) r hr
  apply (cancel_mono (F.injectiveComplexDerivedUnitIso J).hom).1
  dsimp only [boundedInjectiveModelIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [F.rightDerivedFunctorPlusUnit.naturality g, Iso.inv_hom_id_assoc]
  simp only [← Functor.map_comp]
  exact congrArg (fun t => F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map t)) h.symm

end CategoryTheory.Functor
