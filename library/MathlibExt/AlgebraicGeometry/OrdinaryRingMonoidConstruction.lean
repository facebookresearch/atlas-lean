/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeIndDifferentialContexts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Sites.Point.IsMonoidalW
import Mathlib.Topology.Sheaves.Points
import Mathlib.Topology.Sheaves.Forget

/-!
# The ordinary monoid of a sheaf of complex algebras

Fix a sheafification for presheaves of complex vector spaces on `X`, a compact-sheaf source,
and an ind-sheaf context with its sectionwise unitor and associator laws. A ring sheaf whose
section rings are `ℂ`-algebras with scalar-preserving restrictions then gives a monoid for the
chosen sheafified tensor: its unit and multiplication come from the original section algebras.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BetaDifferentialRingModels

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory Opposite TopologicalSpace
open CompactSupportIndSheaves IndSheafCoefficientModels IndSheafMonoidalModels
open NativeIndDifferentialContexts RingedComplexCoefficientModels PresheafRingMonoidModels

section

variable {X : TopCat.{0}} [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)]
  [O : OrdinaryMonoidalSource ℂ X]

private def tensorGenerators (F G : OrdinarySheaf ℂ X) :
    F.obj ⊗ G.obj ⟶ (F ⊗ G).obj :=
  toSheafify (Opens.grothendieckTopology X) _ ≫ (O.tensorComparison.inv.app (F, G)).hom

private lemma tensorGenerators_mem (F G : OrdinarySheaf ℂ X) :
    (Opens.grothendieckTopology X).W (tensorGenerators F G) := by
  let J := Opens.grothendieckTopology X
  exact J.W.comp_mem _ _ (J.W_toSheafify _)
    (J.W.of_isIso ((sheafToPresheaf J (ModuleCat ℂ)).map (O.tensorComparison.app (F, G)).inv))

private lemma triple_ext {F G H K : OrdinarySheaf ℂ X} {p q : (F ⊗ G) ⊗ H ⟶ K}
    (h : ∀ U a b c, (p.hom.app (op U)).hom
        (sourceTensorSection ℂ X _ H U (sourceTensorSection ℂ X F G U a b) c) =
      (q.hom.app (op U)).hom
        (sourceTensorSection ℂ X _ H U (sourceTensorSection ℂ X F G U a b) c)) : p = q := by
  let J := Opens.grothendieckTopology X
  have h₁ := tensorGenerators_mem (F ⊗ G) H
  have h₂ := J.W.whiskerRight_mem _ (tensorGenerators_mem F G) H.obj
  apply Sheaf.hom_ext
  apply (h₁ _ K.property).1
  apply (h₂ _ K.property).1
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact TensorProduct.ext_threefold (h U.unop)

private lemma tensorMap_section {F G F' G' : OrdinarySheaf ℂ X} (p : F ⟶ F') (q : G ⟶ G')
    (U : Opens X) (a : F.obj.obj (op U)) (b : G.obj.obj (op U)) :
    ((p ⊗ₘ q).hom.app (op U)).hom (sourceTensorSection ℂ X F G U a b) =
      sourceTensorSection ℂ X F' G' U ((p.hom.app _).hom a) ((q.hom.app _).hom b) := by
  let J := Opens.grothendieckTopology X
  have h := congrArg (fun m : (ordinaryTensor ℂ X).obj (F, G) ⟶ F' ⊗ G' ↦ m.hom)
    (O.tensorComparison.inv.naturality (X := (F, G)) (Y := (F', G')) (p, q))
  change sheafifyMap J (p.hom ⊗ₘ q.hom) ≫ _ = _ ≫ (p ⊗ₘ q).hom at h
  have e : (p.hom ⊗ₘ q.hom) ≫ tensorGenerators F' G' = tensorGenerators F G ≫ (p ⊗ₘ q).hom := by
    unfold tensorGenerators
    erw [← Category.assoc, toSheafify_naturality, Category.assoc, h, Category.assoc]
  exact (congrArg (fun m ↦ (ModuleCat.Hom.hom m) (a ⊗ₜ[ℂ] b)) (NatTrans.congr_app e (op U))).symm

variable (R : TopCat.Sheaf RingCat.{0} X) [ComplexRingSheafSource X R]

omit [HasSheafify (Opens.grothendieckTopology X) (ModuleCat ℂ)] O in
private lemma coefficientSheaf : RingCoefficientSheafSource X R :=
  ⟨(TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat ℂ)) _).2
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat) R.obj).1 R.property)⟩

attribute [local instance] PresheafRingMonoidModels.sectionAlgebra

private def sectionOne : (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℂ ℂ) ⟶
    ringModulePresheaf X R where
  app U := ModuleCat.ofHom (Algebra.linearMap ℂ (R.obj.obj U))
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact (ComplexRingSheafSource.natural (X := X) (R := R) i.unop.le c).symm

private def sectionMul : ringModulePresheaf X R ⊗ ringModulePresheaf X R ⟶
    ringModulePresheaf X R where
  app U := ModuleCat.ofHom (TensorProduct.lift (LinearMap.mul ℂ (R.obj.obj U)))
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    exact ((R.obj.map i).hom.map_mul a b).symm

private abbrev coeff := ringCoefficientSheaf X R (coefficientSheaf R)

private def unit : 𝟙_ (OrdinarySheaf ℂ X) ⟶ coeff R :=
  O.unitComparison.hom ≫ ⟨sheafifyLift _ (sectionOne R) (coeff R).property⟩

private def multiplication : coeff R ⊗ coeff R ⟶ coeff R :=
  O.tensorComparison.hom.app (coeff R, coeff R) ≫ ⟨sheafifyLift _ (sectionMul R) (coeff R).property⟩

private lemma unit_value (U : Opens X) (c : ℂ) :
    ((unit R).hom.app (op U)).hom (sourceUnitSection ℂ X U c) =
      algebraMap ℂ (R.obj.obj (op U)) c := by
  have e : O.unitComparison.inv ≫ unit R = ⟨sheafifyLift _ (sectionOne R) (coeff R).property⟩ := by
    simp [unit]
  have v := congrArg (fun m : coefficientUnitSheaf ℂ X ⟶ coeff R ↦
    (m.hom.app (op U)).hom (ordinaryUnitSection ℂ X U c)) e
  exact v.trans (congrArg (fun m ↦ (ModuleCat.Hom.hom m) c)
    (NatTrans.congr_app (toSheafify_sheafifyLift _ (sectionOne R) (coeff R).property) (op U)))

private lemma multiplication_value (U : Opens X) (a b : R.obj.obj (op U)) :
    ((multiplication R).hom.app (op U)).hom (sourceTensorSection ℂ X (coeff R) (coeff R) U a b) =
      a * b := by
  have e : (O.tensorComparison.app (coeff R, coeff R)).inv ≫ multiplication R =
      ⟨sheafifyLift _ (sectionMul R) (coeff R).property⟩ := by
    unfold multiplication
    exact Iso.inv_hom_id_assoc _ _
  have v := congrArg (fun m : (ordinaryTensor ℂ X).obj (coeff R, coeff R) ⟶ coeff R ↦
    (m.hom.app (op U)).hom (ordinaryTensorSection ℂ X (coeff R) (coeff R) U a b)) e
  exact v.trans (congrArg (fun m ↦ (ModuleCat.Hom.hom m) (a ⊗ₜ[ℂ] b))
    (NatTrans.congr_app (toSheafify_sheafifyLift _ (sectionMul R) (coeff R).property) (op U)))

end

variable {X : TopCat.{0}} [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)]
  [CompactSheafSource ℂ X] [C : IndSpaceSource X]
  (R : TopCat.Sheaf RingCat.{0} X) [ComplexRingSheafSource X R]

private lemma section_injective {X : TopCat.{0}} {F G : OrdinarySheaf ℂ X} (e : F ≅ G)
    (U : (Opens X)ᵒᵖ) :
    Function.Injective (e.hom.hom.app U).hom :=
  (ConcreteCategory.bijective_of_isIso (((sheafToPresheaf _ _).mapIso e).app U).hom).1

private lemma unit_mul : unit R ▷ coeff R ≫ multiplication R = (λ_ (coeff R)).hom := by
  rw [← tensorHom_id]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let a := ((λ_ (coeff R)).hom.hom.app U).hom z
  have hz := C.leftUnitValues (coeff R) U.unop a
  have ez := section_injective (λ_ (coeff R)) U hz
  rw [← ez]
  change ((multiplication R).hom.app U).hom (((unit R ⊗ₘ 𝟙 (coeff R)).hom.app U).hom _) = _
  rw [tensorMap_section, unit_value]
  erw [multiplication_value R U.unop, hz]
  simp only [map_one]
  exact @one_mul (R.obj.obj U) _ a

private lemma mul_unit : coeff R ◁ unit R ≫ multiplication R = (ρ_ (coeff R)).hom := by
  rw [← id_tensorHom]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let a := ((ρ_ (coeff R)).hom.hom.app U).hom z
  have hz := C.rightUnitValues (coeff R) U.unop a
  have ez := section_injective (ρ_ (coeff R)) U hz
  rw [← ez]
  change ((multiplication R).hom.app U).hom (((𝟙 (coeff R) ⊗ₘ unit R).hom.app U).hom _) = _
  rw [tensorMap_section, unit_value]
  erw [multiplication_value R U.unop, hz]
  simp only [map_one]
  exact @mul_one (R.obj.obj U) _ a

private lemma multiplication_assoc : multiplication R ▷ coeff R ≫ multiplication R =
    (α_ (coeff R) (coeff R) (coeff R)).hom ≫ coeff R ◁ multiplication R ≫ multiplication R := by
  rw [← tensorHom_id, ← id_tensorHom]
  apply triple_ext
  intro U a b c
  let F := coeff R
  change ((multiplication R).hom.app _).hom (((multiplication R ⊗ₘ 𝟙 F).hom.app _).hom _) =
    ((multiplication R).hom.app _).hom (((𝟙 F ⊗ₘ multiplication R).hom.app _).hom
      (((α_ F F F).hom.hom.app _).hom _))
  erw [C.associatorValues F F F U a b c, tensorMap_section, tensorMap_section,
    multiplication_value R U, multiplication_value R U, multiplication_value R U,
    multiplication_value R U]
  exact @mul_assoc (R.obj.obj (op U)) _ a b c

/-- Assume sheafification for presheaves of complex vector spaces on `X` and a compact-sheaf
and ind-sheaf context with sectionwise unitor and associator laws. For a sheaf `R` of rings
with restriction-compatible `ℂ`-algebra structures, its coefficient presheaf is a sheaf. It
carries an ordinary tensor monoid whose unit and product on sections are those of `R`. -/
def ordinaryRingMonoidData :
    (S : RingCoefficientSheafSource X R) ×' OrdinaryRingMonoidSource X R S :=
  ⟨coefficientSheaf R,
    { monoid := { one := unit R, mul := multiplication R, one_mul := unit_mul R,
                  mul_one := mul_unit R, mul_assoc := multiplication_assoc R }
      unitValue := unit_value R
      multiplyValue := multiplication_value R }⟩

end MathlibExt.AlgebraicGeometry.BetaDifferentialRingModels
