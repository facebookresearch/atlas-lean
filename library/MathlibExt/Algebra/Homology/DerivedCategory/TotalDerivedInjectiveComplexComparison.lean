/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedInjectiveComplexModelComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedComplexUnitComparison

/-!
# A chosen bounded-below model computes total derived values

The original quasi-isomorphism to a bounded-below injective complex gives an
isomorphism from the canonical total derived value to the localized termwise
image of that model. It is the composite of two proved comparisons: restriction
of the total right-derived functor to bounded-below complexes, and computation
of the bounded functor on the chosen injective complex. The original termwise
map agrees with the same model augmentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory.Functor

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]
variable (hC : ∀ K : CochainComplex C ℤ,
  ∃ (I : CochainComplex C ℤ) (q : K ⟶ I), I.IsKInjective ∧ QuasiIso q)
variable (RF : DerivedCategory C ⥤ DerivedCategory D)
variable (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
  DerivedCategory.Qh ⋙ RF)
variable [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
variable {K : CochainComplex.Plus C} (I : CochainComplex.Plus (InjectiveObject C))
variable (q : K ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj I)
variable (hq : CochainComplex.Plus.quasiIso C q)

/-- The actual total derived value is computed by the chosen bounded-below injective model.

The map \(RF(K)\to Q(FI)\) is the inverse canonical Plus-to-total comparison
followed by the localized map of the proved bounded-model isomorphism. No model
agreement is given as a hypothesis. -/
def totalDerivedInjectiveModelIso :
    RF.obj ((DerivedCategory.Plus.ι (C := C)).obj (DerivedCategory.Plus.Q.obj K)) ≅
      (DerivedCategory.Plus.ι (C := D)).obj
        (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj
          ((InjectiveObject.ι C).mapCochainComplexPlus.obj I))) :=
  ((F.rightDerivedFunctorPlusUnboundedIso hC RF α).app
    (DerivedCategory.Plus.Q.obj K)).symm ≪≫
      (DerivedCategory.Plus.ι (C := D)).mapIso (F.boundedInjectiveModelIso I q hq)

/-- The actual termwise-to-total unit becomes the original model augmentation under the comparison.

The equation is \(\eta^{\rm total}_Kc_q=Q(Fq)\) after inclusion in the
unbounded derived category. It identifies the maps from the original complex. -/
@[reassoc]
theorem totalDerivedInjectiveModelIso_unit :
    (F.rightDerivedFunctorPlusToUnbounded hC RF α).app K ≫
      (F.totalDerivedInjectiveModelIso hC RF α I q hq).hom =
        (DerivedCategory.Plus.ι (C := D)).map
          ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map q) := by
  rw [rightDerivedFunctorPlusToUnbounded_app]
  dsimp only [totalDerivedInjectiveModelIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
    boundedInjectiveModelIso_unit]

/-- Every cohomological degree has the actual model-to-total comparison.

Applying \(H^n\) to the preceding complex isomorphism gives
\(H^n(RF K)\simeq H^n(Q(FI))\), for all integers \(n\). -/
def totalDerivedInjectiveModelHomologyIso (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).obj
      (RF.obj ((DerivedCategory.Plus.ι (C := C)).obj (DerivedCategory.Plus.Q.obj K))) ≅
        (DerivedCategory.homologyFunctor D n).obj
          ((DerivedCategory.Plus.ι (C := D)).obj
            (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj
              ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)))) :=
  (DerivedCategory.homologyFunctor D n).mapIso
    (F.totalDerivedInjectiveModelIso hC RF α I q hq)

/-- The homology comparison retains the original termwise unit in every degree.

The equality is \(H^n(\eta^{\rm total}_K)H^n(c_q)=H^n(Q(Fq))\), with the
same augmentation \(q\) as in the model's defining data. -/
@[reassoc]
theorem totalDerivedInjectiveModelHomologyIso_unit (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).map
        ((F.rightDerivedFunctorPlusToUnbounded hC RF α).app K) ≫
      (F.totalDerivedInjectiveModelHomologyIso hC RF α I q hq n).hom =
        (DerivedCategory.homologyFunctor D n).map
          ((DerivedCategory.Plus.ι (C := D)).map
            ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map q)) := by
  dsimp only [totalDerivedInjectiveModelHomologyIso, Functor.mapIso_hom]
  rw [← Functor.map_comp, totalDerivedInjectiveModelIso_unit]

variable {L : CochainComplex.Plus C}
variable (J : CochainComplex.Plus (InjectiveObject C))
variable (r : L ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj J)
variable (hr : CochainComplex.Plus.quasiIso C r)

/-- A commuting original square of model augmentations gives naturality of total comparison.

For \(f:K\to L\), \(g:I\to J\), and \(qg=fr\), the equation is
\(RF(f)c_r=c_qQ(Fg)\). The equality uses the actual model maps, not a
preselected agreement isomorphism or an equality of types. -/
@[reassoc]
theorem totalDerivedInjectiveModelIso_naturality (f : K ⟶ L)
    (g : (InjectiveObject.ι C).mapCochainComplexPlus.obj I ⟶
      (InjectiveObject.ι C).mapCochainComplexPlus.obj J)
    (h : q ≫ g = f ≫ r) :
    RF.map ((DerivedCategory.Plus.ι (C := C)).map (DerivedCategory.Plus.Q.map f)) ≫
      (F.totalDerivedInjectiveModelIso hC RF α J r hr).hom =
        (F.totalDerivedInjectiveModelIso hC RF α I q hq).hom ≫
          (DerivedCategory.Plus.ι (C := D)).map
            ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map g) := by
  dsimp only [totalDerivedInjectiveModelIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [← Category.assoc,
    (F.rightDerivedFunctorPlusUnboundedIso hC RF α).inv.naturality,
    Category.assoc, ← Functor.map_comp, boundedInjectiveModelIso_naturality F I q hq J r hr f g h,
    Functor.map_comp, Category.assoc]

end CategoryTheory.Functor
