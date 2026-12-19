/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleCarrierTransport
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
Consumers with independent category universes and no closedness, additional limits, cohesion or
scalar commutativity. Each operation is read from the constructed module's supplied data rather
than inferred through the original carrier's group instance.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

universe v u

namespace ModuleCarrierTransportTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R]

section AdditionPreservingMaps

variable {P N : C} [AddMonObj P] [AddGrpObj N] (f : P ⟶ N)
  (h : σ[P] ≫ f = (f ⊗ₘ f) ≫ σ[N])

example : ζ[P] ≫ f = ζ[N] := by
  let := IsAddMonHom.ofAddHom f h
  exact IsAddMonHom.zero_hom f

example {A : C} (x y : A ⟶ P) : (x + y) ≫ f = x ≫ f + y ≫ f := by
  let := IsAddMonHom.ofAddHom f h
  exact AddMonObj.add_comp x y f

end AdditionPreservingMaps

section OriginalAdditiveGroup

variable (P : C) [AddGrpObj P] (M : ModuleObjCat R) (e : P ≅ M.X) (s : R ⊗ P ⟶ P)
  (hadd : σ[P] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
  (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X])

example : (ModuleObjCat.ofOriginalOperations P M e s hadd hsmul).X = P := rfl

example :
    (ModuleObjCat.ofOriginalOperations P M e s hadd hsmul).moduleObj.toAddGrpObj =
      (inferInstance : AddGrpObj P) := rfl

example : (ModuleObjCat.ofOriginalOperations P M e s hadd hsmul).moduleObj.toModObj.smul = s :=
  rfl

example : ((ModuleObjCat.ofOriginalOperationsIso P M e s hadd hsmul).hom).hom = e.hom := by
  simp

example : ((ModuleObjCat.ofOriginalOperationsIso P M e s hadd hsmul).inv).hom = e.inv := by
  simp

example :
    (ModuleObjCat.ofOriginalOperationsIso P M e s hadd hsmul).hom ≫
      (ModuleObjCat.ofOriginalOperationsIso P M e s hadd hsmul).inv = 𝟙 _ := by
  simp

example {A : C} (r : A ⟶ R) (x : A ⟶ P) :
    (ModuleObjCat.ofOriginalOperationsIso P M e s hadd hsmul).hom.linearMap A
        (lift r x ≫ s) = r • (x ≫ e.hom) := by
  let N := ModuleObjCat.ofOriginalOperations P M e s hadd hsmul
  let E := ModuleObjCat.ofOriginalOperationsIso P M e s hadd hsmul
  let : ModuleObj R P := N.moduleObj
  let : AddGrpObj P := N.moduleObj.toAddGrpObj
  let F : (A ⟶ P) →ₗ[(A ⟶ R)] (A ⟶ M.X) :=
    E.hom.linearMap A
  have hF : F x = x ≫ e.hom := rfl
  have hs : γ[R,P] = s := rfl
  simpa only [hF, Hom.smul_def, hs] using F.map_smul r x

example :
    (ModuleObjCat.ofOriginalOperationsIso P M e s hadd hsmul).inv ≫
      (ModuleObjCat.ofOriginalOperationsIso P M e s hadd hsmul).hom = 𝟙 M := by
  simp

example : (ModuleObjCat.ofOriginalOperations P M e s hadd hsmul).moduleObj.toAddGrpObj =
    (inferInstance : AddGrpObj P) :=
  ModuleObjCat.ofOriginalOperations_addGrpObj P M e s hadd hsmul

example : (ModuleObjCat.ofOriginalOperations P M e s hadd hsmul).moduleObj.toModObj.smul = s :=
  ModuleObjCat.ofOriginalOperations_smul P M e s hadd hsmul

end OriginalAdditiveGroup

section OriginalMultiplicativeGroup

variable (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X) (s : R ⊗ P.X ⟶ P.X)
  (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
  (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X])

example : (ModuleObjCat.ofGroupOperations P M e s hadd hsmul).X = P.X := rfl

example :
    (ModuleObjCat.ofGroupOperations P M e s hadd hsmul).moduleObj.toAddGrpObj.zero = P.grp.one :=
  rfl

example :
    (ModuleObjCat.ofGroupOperations P M e s hadd hsmul).moduleObj.toAddGrpObj.add = P.grp.mul :=
  rfl

example :
    (ModuleObjCat.ofGroupOperations P M e s hadd hsmul).moduleObj.toAddGrpObj.neg = P.grp.inv :=
  rfl

example : (ModuleObjCat.ofGroupOperations P M e s hadd hsmul).moduleObj.toModObj.smul = s := rfl

example : ((ModuleObjCat.ofGroupOperationsIso P M e s hadd hsmul).hom).hom = e.hom := by simp

example : ((ModuleObjCat.ofGroupOperationsIso P M e s hadd hsmul).inv).hom = e.inv := by simp

example :
    (ModuleObjCat.ofGroupOperationsIso P M e s hadd hsmul).inv ≫
      (ModuleObjCat.ofGroupOperationsIso P M e s hadd hsmul).hom = 𝟙 M := by
  simp

example : P.grp.inv ≫ e.hom = e.hom ≫ M.moduleObj.toAddGrpObj.neg := by
  let N := ModuleObjCat.ofGroupOperations P M e s hadd hsmul
  let E := ModuleObjCat.ofGroupOperationsIso P M e s hadd hsmul
  have h := @AddGrpObj.neg_hom C _ _ P.X M.X N.moduleObj.toAddGrpObj
    M.moduleObj.toAddGrpObj E.hom.hom E.hom.isModuleObjHom.toIsAddMonHom
  simpa [E, N] using h

end OriginalMultiplicativeGroup

section ArbitraryCarrier

variable (M : ModuleObjCat R) {P : C} (e : P ≅ M.X)

example : (ModuleObjCat.ofCarrierIso M e).X = P := rfl

example : ((ModuleObjCat.ofCarrierIsoIso M e).hom).hom = e.hom := by simp

example : ((ModuleObjCat.ofCarrierIsoIso M e).inv).hom = e.inv := by simp

example : (ModuleObjCat.forget R).mapIso (ModuleObjCat.ofCarrierIsoIso M e) = e := by
  ext
  simp
  rfl

example : (ModuleObjCat.ofCarrierIso M e).moduleObj.toAddGrpObj.zero = ζ[M.X] ≫ e.inv :=
  ModuleObjCat.ofCarrierIso_zero M e

example : (ModuleObjCat.ofCarrierIso M e).moduleObj.toAddGrpObj.add =
    (e.hom ⊗ₘ e.hom) ≫ σ[M.X] ≫ e.inv := ModuleObjCat.ofCarrierIso_add M e

example : (ModuleObjCat.ofCarrierIso M e).moduleObj.toAddGrpObj.neg =
    e.hom ≫ AddGrpObj.neg (X := M.X) ≫ e.inv := ModuleObjCat.ofCarrierIso_neg M e

example : (ModuleObjCat.ofCarrierIso M e).moduleObj.toModObj.smul =
    (R ◁ e.hom) ≫ γ[R,M.X] ≫ e.inv := ModuleObjCat.ofCarrierIso_smul M e

example : (ModuleObjCat.ofCarrierIsoIso M e).inv ≫
    (ModuleObjCat.ofCarrierIsoIso M e).hom = 𝟙 M := by
  simp

end ArbitraryCarrier

section IsoPackaging

variable {M N P : ModuleObjCat R} (e : M.X ≅ N.X) (f : N.X ≅ P.X)
  [IsModuleObjHom R e.hom] [IsModuleObjHom R f.hom]

example : (ModuleObjCat.forget R).mapIso
      ((ModuleObjCat.isoOfCarrier e).trans (ModuleObjCat.isoOfCarrier f)) = e.trans f := by
  simp
  rfl

example (M : ModuleObjCat R) : (ModuleObjCat.forget R).mapIso (Iso.refl M) = Iso.refl M.X := by
  simp
  rfl

example : ModuleObjCat.isoOfCarrier
    (linear := by change IsModuleObjHom R (e.hom ≫ f.hom); infer_instance) (e.trans f) =
    (ModuleObjCat.isoOfCarrier e).trans (ModuleObjCat.isoOfCarrier f) :=
  ModuleObjCat.isoOfCarrier_trans e f

example (M : ModuleObjCat R) : ModuleObjCat.isoOfCarrier
    (linear := by change IsModuleObjHom R (𝟙 M.X); infer_instance) (Iso.refl M.X) =
    Iso.refl M := ModuleObjCat.isoOfCarrier_refl M

example : ((ModuleObjCat.isoOfCarrier e).inv).hom = e.inv := by simp

example : (ModuleObjCat.forget R).mapIso (ModuleObjCat.isoOfCarrier e) = e :=
  ModuleObjCat.mapIso_isoOfCarrier e

example (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X) (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ModuleObjCat.ofGroupOperations P M e s hadd hsmul).moduleObj.toAddGrpObj.zero = P.grp.one :=
  ModuleObjCat.ofGroupOperations_zero P M e s hadd hsmul

example (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X) (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ModuleObjCat.ofGroupOperations P M e s hadd hsmul).moduleObj.toAddGrpObj.add = P.grp.mul :=
  ModuleObjCat.ofGroupOperations_add P M e s hadd hsmul

example (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X) (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ModuleObjCat.ofGroupOperations P M e s hadd hsmul).moduleObj.toAddGrpObj.neg = P.grp.inv :=
  ModuleObjCat.ofGroupOperations_neg P M e s hadd hsmul

example (P : Grp C) (M : ModuleObjCat R) (e : P.X ≅ M.X) (s : R ⊗ P.X ⟶ P.X)
    (hadd : P.grp.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ σ[M.X])
    (hsmul : s ≫ e.hom = (R ◁ e.hom) ≫ γ[R,M.X]) :
    (ModuleObjCat.ofGroupOperations P M e s hadd hsmul).moduleObj.toModObj.smul = s :=
  ModuleObjCat.ofGroupOperations_smul P M e s hadd hsmul

end IsoPackaging

section IntegerTranslation

open ModuleObjCat

@[instance_reducible]
private def integerRingObj : RingObj (C := Type) Int where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2

local instance : RingObj (C := Type) Int := integerRingObj

private def shiftIso : (Int : Type) ≅ Int where
  hom := ↾fun x ↦ x + 1
  inv := ↾fun x ↦ x - 1
  hom_inv_id := by ext x; exact add_sub_cancel_right x 1
  inv_hom_id := by ext x; exact sub_add_cancel x 1

/-- Translation pulls zero back to `-1`, not the ordinary zero integer. -/
example :
    (ofCarrierIso (regular (Int : Type)) shiftIso).moduleObj.toAddGrpObj.zero
      PUnit.unit = -1 := rfl

example (x y : Int) :
    (ofCarrierIso (regular (Int : Type)) shiftIso).moduleObj.toAddGrpObj.add
      (x, y) = (x + 1) + (y + 1) - 1 := rfl

example (x : Int) :
    (ofCarrierIso (regular (Int : Type)) shiftIso).moduleObj.toAddGrpObj.neg
      x = -(x + 1) - 1 := rfl

example (r x : Int) :
    (ofCarrierIso (regular (Int : Type)) shiftIso).moduleObj.toModObj.smul
      (r, x) = r * (x + 1) - 1 := rfl

/-- The nonidentity comparison has forward `2 ↦ 3` and inverse `3 ↦ 2`. -/
example :
    (show Int ⟶ Int from
      (ofCarrierIsoIso (regular (Int : Type)) shiftIso).hom.hom) 2 = 3 := rfl

example :
    (show Int ⟶ Int from
      (ofCarrierIsoIso (regular (Int : Type)) shiftIso).inv.hom) 3 = 2 := rfl

end IntegerTranslation

end ModuleCarrierTransportTest
