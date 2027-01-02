/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.NatProductTotalCoefficientUnit
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Data.ZMod.Basic

/-!
# A nonexact Hom coefficient on an actual injective product-total model

Over $R=\mathbb Z/4$, let $k=\mathbb Z/2$ with its native restricted scalar
action. The additive functor $\operatorname{Hom}_R(k,-)$ sends the actual
epimorphism $R\to k$ to zero, so it is not exact. Its chosen native injective
resolution still gives the actual finite-diagonal product-total model and
the original degree-zero derived unit. The unit is invertible because Hom
preserves finite limits, and the identity of $k$ gives a nonzero actual
class in this mapped-cell product-total model.

The data below use the native scalar restriction and injective resolution
constructors. No periodic resolution or computed Ext value is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ Opposite

namespace MathlibExtTest.NatInjectiveProductTotalNonexactHom

private abbrev R := ZMod 4
private abbrev K := ZMod 2
private def reduction : R →+* K := ZMod.castHom (by decide : 2 ∣ 4) K
private abbrev regular : ModuleCat.{0} R := ModuleCat.of R R
private def residue : ModuleCat.{0} R :=
  (ModuleCat.restrictScalars reduction).obj (ModuleCat.of K K)

private def quotient : regular ⟶ residue :=
  ModuleCat.ofHom (X := regular) (Y := residue)
    { toFun := fun x => reduction x
      map_add' := reduction.map_add
      map_smul' := fun r x => reduction.map_mul r x }

private lemma quotient_apply (x : R) : quotient x = reduction x := rfl

private instance quotient_epi : Epi quotient :=
  (ModuleCat.epi_iff_surjective quotient).2 (ZMod.castHom_surjective (by decide : 2 ∣ 4))

private lemma residue_two_smul (x : residue) : (2 : R) • x = 0 := by
  change reduction (2 : R) * (show K from x) = (0 : K)
  rw [show reduction (2 : R) = 0 by decide, zero_mul]

private lemma Hom_quotient_zero (f : residue ⟶ regular) : f ≫ quotient = 0 := by
  ext x
  have hx : (2 : R) * f x = 0 := by
    change (2 : R) • f x = 0
    rw [← f.hom.map_smul, residue_two_smul, map_zero]
  have h : ∀ y : R, (2 : R) * y = 0 → reduction y = 0 := by decide
  change reduction (f x) = 0
  exact h (f x) hx

private def F : ModuleCat.{0} R ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (op residue)

private instance F_additive : F.Additive := by
  dsimp [F]
  infer_instance

private instance F_preservesFiniteLimits : PreservesFiniteLimits F := by
  dsimp [F]
  infer_instance

private lemma F_map_quotient_zero : F.map quotient = 0 := by
  ext f
  change f ≫ quotient = 0
  exact Hom_quotient_zero f

private lemma residue_id_ne_zero : (𝟙 residue : residue ⟶ residue) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : residue ⟶ residue => (f.hom (1 : K) : K)) h
  change (1 : K) = (0 : K) at h1
  exact (by decide : (1 : K) ≠ 0) h1

private lemma F_map_quotient_not_epi : ¬ Epi (F.map quotient) := by
  intro h
  let x : F.obj residue := (𝟙 residue : residue ⟶ residue)
  obtain ⟨f, hf⟩ := (AddCommGrpCat.epi_iff_surjective (F.map quotient)).1 h x
  have hx : (F.map quotient).hom f = x := hf
  rw [F_map_quotient_zero, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] at hx
  exact residue_id_ne_zero (show (𝟙 residue : residue ⟶ residue) = 0 from hx.symm)

private lemma F_not_preservesHomology : ¬ F.PreservesHomology := by
  intro h
  letI : F.PreservesHomology := h
  letI : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  exact F_map_quotient_not_epi (inferInstance : Epi (F.map quotient))

private def I : InjectiveResolution residue := injectiveResolution residue

private abbrev mappedModel :
    HomologicalComplex₂ AddCommGrpCat.{0}ᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HomologicalComplex₂.mapBicomplex F.op (InjectiveResolution.natProductModelBicomplex I)

private abbrev totalModel : CochainComplex AddCommGrpCat.{0} ℕ :=
  HomologicalComplex₂.natOppositeTotal mappedModel

private abbrev zeroDerivedChart :
    HomologicalComplex.homology totalModel 0 ≅ (F.rightDerived 0).obj residue :=
  I.natProductModelCoefficientRightDerivedIso F 0

private def zeroUnitIso : F.obj residue ≅ HomologicalComplex.homology totalModel 0 :=
  asIso (F.toRightDerivedZero.app residue) ≪≫ zeroDerivedChart.symm

private lemma zeroUnitIso_hom :
    zeroUnitIso.hom = I.natProductModelCoefficientHomologyUnit F := by
  let e := zeroDerivedChart
  let u : F.obj residue ⟶ HomologicalComplex.homology totalModel 0 :=
    I.natProductModelCoefficientHomologyUnit F
  let η : F.obj residue ⟶ (F.rightDerived 0).obj residue := F.toRightDerivedZero.app residue
  have hUnit : u ≫ e.hom = η := I.natProductModelCoefficientHomologyUnit_rightDerived F
  have hIso : zeroUnitIso.hom ≫ e.hom = η := by
    change (η ≫ e.inv) ≫ e.hom = η
    exact (Category.assoc η e.inv e.hom).trans
      ((congrArg (fun g => η ≫ g) e.inv_hom_id).trans (Category.comp_id η))
  exact (cancel_mono e.hom).1 (hIso.trans hUnit.symm)

private abbrev totalHomologyZero : AddCommGrpCat.{0} :=
  HomologicalComplex.homology (C := AddCommGrpCat.{0}) totalModel (0 : ℕ)

private def actualIdentityClass : ↥totalHomologyZero :=
  (I.natProductModelCoefficientHomologyUnit F).hom
    (show F.obj residue from (𝟙 residue : residue ⟶ residue))

private lemma actualIdentityClass_ne_zero : actualIdentityClass ≠ 0 := by
  let u : F.obj residue ⟶ HomologicalComplex.homology totalModel 0 :=
    I.natProductModelCoefficientHomologyUnit F
  have hm : Mono u := by
    change Mono (I.natProductModelCoefficientHomologyUnit F)
    rw [← zeroUnitIso_hom]
    infer_instance
  have hu : Function.Injective u := (AddCommGrpCat.mono_iff_injective u).1 hm
  let x : F.obj residue := (𝟙 residue : residue ⟶ residue)
  intro h
  have hx : u x = (0 : ↥totalHomologyZero) := h
  have hzero : u (0 : F.obj residue) = (0 : ↥totalHomologyZero) :=
    u.hom.map_zero
  exact residue_id_ne_zero (show (𝟙 residue : residue ⟶ residue) = 0 from
    hu (hx.trans hzero.symm))

example : Epi quotient := inferInstance
example : F.map quotient = 0 := F_map_quotient_zero
example : ¬ Epi (F.map quotient) := F_map_quotient_not_epi
example : ¬ F.PreservesHomology := F_not_preservesHomology
example : zeroUnitIso.hom = I.natProductModelCoefficientHomologyUnit F := zeroUnitIso_hom
example : actualIdentityClass ≠ 0 := actualIdentityClass_ne_zero
example : I.natProductModelCoefficientCycleUnit F ≫ HomologicalComplex.iCycles totalModel (0 : ℕ) =
    (I.natProductModelCoefficientAugmentation F).f 0 :=
  I.natProductModelCoefficientCycleUnit_inclusion F
example : I.natProductModelCoefficientAugmentation F ≫
    (I.natProductModelCoefficientResolutionIso F).hom =
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (InjectiveResolution.ι I) :=
  I.natProductModelCoefficientAugmentation_resolution F
example : I.natProductModelCoefficientHomologyUnit F ≫
    (I.natProductModelCoefficientRightDerivedIso F 0).hom = F.toRightDerivedZero.app residue :=
  I.natProductModelCoefficientHomologyUnit_rightDerived F

end MathlibExtTest.NatInjectiveProductTotalNonexactHom
