/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingFunctor
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
Consumer checks for transport of internal rings along strong monoidal functors between braided
Cartesian categories with independent universes: the image operations, the braiding
compatibility, both distributivity laws on generalized points, natural transformations with their
inverse components, and the nonidentity precomposition functor between presheaf categories.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj RingObj CategoryTheory.Obj

universe w v₁ v₂ u₁ u₂

namespace RingFunctorTest

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]

example (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) : (F.mapRingObj.obj R).X = F.obj R.X := rfl

example (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) :
    μ[(F.mapRingObj.obj R).X] = Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X] := rfl

example (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) :
    σ[(F.mapRingObj.obj R).X] = Functor.LaxMonoidal.μ F R.X R.X ≫ F.map σ[R.X] := rfl

example (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) :
    η[(F.mapRingObj.obj R).X] = Functor.LaxMonoidal.ε F ≫ F.map η[R.X] := rfl

example (F : C ⥤ D) [F.Monoidal] {R S : RingObjCat C} (f : R ⟶ S) :
    (F.mapRingObj.map f).hom = F.map f.hom := rfl

example (F : C ⥤ D) [F.Monoidal] (X Y : C) :
    Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
      (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X :=
  Functor.Monoidal.μ_map_braiding F X Y

example (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) {A : D}
    (a b c : A ⟶ (F.mapRingObj.obj R).X) :
    a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c :=
  ⟨mul_add a b c, add_mul a b c⟩

example (F : C ⥤ D) [F.Monoidal] (R : CommRingObjCat C) {A : D}
    (a b : A ⟶ (F.mapCommRingObj.obj R).X) : a * b = b * a := mul_comm a b

example (F : C ⥤ D) [F.Monoidal] {R S : CommRingObjCat C} (f : R ⟶ S) :
    (F.mapCommRingObj.map f).hom = F.map f.hom := rfl

example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) (R : RingObjCat C) :
    ((Functor.mapRingObjNatTrans α).app R).hom = α.app R.X := rfl

example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) (R : CommRingObjCat C) :
    ((Functor.mapCommRingObjNatTrans α).app R).hom = α.app R.X := rfl

example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (e : F ≅ G) (R : RingObjCat C) :
    ((Functor.mapRingObjNatIso e).hom.app R).hom = e.hom.app R.X ∧
      ((Functor.mapRingObjNatIso e).inv.app R).hom = e.inv.app R.X :=
  ⟨Functor.mapRingObjNatIso_hom_app_hom e R, Functor.mapRingObjNatIso_inv_app_hom e R⟩

example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (e : F ≅ G) (R : CommRingObjCat C) :
    ((Functor.mapCommRingObjNatIso e).hom.app R).hom = e.hom.app R.X ∧
      ((Functor.mapCommRingObjNatIso e).inv.app R).hom = e.inv.app R.X :=
  ⟨Functor.mapCommRingObjNatIso_hom_app_hom e R,
    Functor.mapCommRingObjNatIso_inv_app_hom e R⟩

/-- The inverse component composes with the forward one to the identity ring arrow. -/
example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (e : F ≅ G) (R : RingObjCat C) :
    (Functor.mapRingObjNatIso e).hom.app R ≫ (Functor.mapRingObjNatIso e).inv.app R = 𝟙 _ :=
  Iso.hom_inv_id_app _ R

example (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) :
    (F.mapRingObj.obj R).ringObj = Functor.ringObjObj F R.X := rfl

example (F : C ⥤ D) [F.Monoidal] (R : CommRingObjCat C) :
    (F.mapCommRingObj.obj R).commRingObj = Functor.commRingObjObj F R.X := rfl

example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) (R : RingObjCat C) :
    ((Functor.mapRingObjNatTrans α).app R).isRingHom = Functor.isRingHom_app α R := rfl

/-- The distributivity transport applied to an internal ring's own laws. -/
example (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) :
    (F.obj R.X ◁ (Functor.LaxMonoidal.μ F R.X R.X ≫ F.map σ[R.X])) ≫
        Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X] =
      lift ((F.obj R.X ◁ fst _ _) ≫ Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X])
        ((F.obj R.X ◁ snd _ _) ≫ Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X]) ≫
          Functor.LaxMonoidal.μ F R.X R.X ≫ F.map σ[R.X] :=
  Functor.map_distrib_left F μ[R.X] σ[R.X] (RingObj.mul_add R.X)

example (F : C ⥤ D) [F.Monoidal] (R : RingObjCat C) :
    ((Functor.LaxMonoidal.μ F R.X R.X ≫ F.map σ[R.X]) ▷ F.obj R.X) ≫
        Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X] =
      lift ((fst _ _ ▷ F.obj R.X) ≫ Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X])
        ((snd _ _ ▷ F.obj R.X) ≫ Functor.LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X]) ≫
          Functor.LaxMonoidal.μ F R.X R.X ≫ F.map σ[R.X] :=
  Functor.map_distrib_right F σ[R.X] μ[R.X] σ[R.X] (RingObj.add_mul R.X)

section Precomposition

variable {J K : Type*} [Category J] [Category K] (Φ : J ⥤ K)

/-- Precomposition with `Φ` is a nonidentity strong monoidal functor of presheaf categories; the
transported addition and multiplication at `j` are the original ones at `Φ.obj j`. -/
example (R : RingObjCat (K ⥤ Type w)) (j : J) (x y : R.X.obj (Φ.obj j)) :
    σ[(((Functor.whiskeringLeft J K (Type w)).obj Φ).mapRingObj.obj R).X].app j (x, y) =
        σ[R.X].app (Φ.obj j) (x, y) ∧
      μ[(((Functor.whiskeringLeft J K (Type w)).obj Φ).mapRingObj.obj R).X].app j (x, y) =
        μ[R.X].app (Φ.obj j) (x, y) :=
  ⟨rfl, rfl⟩

/-- A transformation `τ : Φ ⟶ Ψ` gives a nonidentity ring comparison between the two
precomposition functors; its component at `j` is the original restriction `S.X.map (τ.app j)`. -/
example {Ψ : J ⥤ K} (τ : Φ ⟶ Ψ) (S : RingObjCat (K ⥤ Type w)) (j : J) (x : S.X.obj (Φ.obj j)) :
    ((Functor.mapRingObjNatTrans ((Functor.whiskeringLeft J K (Type w)).map τ)).app S).hom.app j x =
      S.X.map (τ.app j) x := rfl

end Precomposition

end RingFunctorTest
