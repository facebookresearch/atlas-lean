/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFEtaleLifts
public import Mathlib.Algebra.Category.MonCat.FilteredColimits
public import MathlibExt.CategoryTheory.CommMonoidColimits

/-!
# Germs of inverse-image generators

Compare maps out of the two geometric stalks by applying the skyscraper adjunctions
and the inverse-image adjunction. Evaluation at a lift computes the stalk comparison
on each generator from the adjunction unit.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

open Scheme (pointSmallEtale)

variable {X T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ T) (f : T ⟶ X) [HasInverseImage f] (A : MonoidSheaf X)

/-- The geometric stalk of a commutative monoid sheaf. -/
abbrev fiberMonoid (A : MonoidSheaf T) : CommMonCat.{u} :=
  (pointSmallEtale s).presheafFiber.obj A.obj

private def outEquiv (M : CommMonCat.{u}) :
    (fiberMonoid s ((monoidPullback f).obj A) ⟶ M) ≃ (fiberMonoid (s ≫ f) A ⟶ M) :=
  (((pointSmallEtale s).skyscraperSheafAdjunction.homEquiv _ M).trans
    ((adjunction f).homEquiv A ((pointSmallEtale s).skyscraperSheaf M))).trans
      ((skyscraperIso s f M).homToEquiv.trans
        ((pointSmallEtale (s ≫ f)).skyscraperSheafAdjunction.homEquiv A M).symm)

private lemma outEquiv_germ {M : CommMonCat.{u}}
    (h : fiberMonoid s ((monoidPullback f).obj A) ⟶ M) (U : X.Etale)
    (a : (pointSmallEtale (s ≫ f)).fiber.obj U) :
    (pointSmallEtale (s ≫ f)).toPresheafFiber U a A.obj ≫ outEquiv s f A M h =
      ((adjunction f).unit.app A).hom.app (op U) ≫
        (pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj U)
          (liftEquiv s f U a) ((monoidPullback f).obj A).obj ≫ h := by
  let ψ := (pointSmallEtale s).skyscraperPresheafHomEquiv h
  let e := (skyscraperIso s f M).hom.hom.app (op U)
  let r := ((adjunction f).unit.app A).hom.app (op U)
  rw [← (pointSmallEtale (s ≫ f)).skyscraperPresheafHomEquiv_app_π]
  have eq : ((pointSmallEtale (s ≫ f)).skyscraperPresheafHomEquiv
      (outEquiv s f A M h)).app (op U) =
      (r ≫ ψ.app (op ((etaleBaseChange f).obj U))) ≫ e := by
    have he := ((pointSmallEtale (s ≫ f)).skyscraperSheafAdjunction.homEquiv A M).apply_symm_apply
      (((adjunction f).homEquiv A _ ((pointSmallEtale s).skyscraperSheafAdjunction.homEquiv
        ((monoidPullback f).obj A) M h)) ≫ (skyscraperIso s f M).hom)
    have d := congrArg (fun z => z.hom.app (op U)) he
    rw [Adjunction.homEquiv_unit (adjunction f)] at d
    have l := (pointSmallEtale (s ≫ f)).skyscraperSheafAdjunction_homEquiv_apply_hom
      (F := A) (outEquiv s f A M h)
    have k := (pointSmallEtale s).skyscraperSheafAdjunction_homEquiv_apply_hom
      (F := (monoidPullback f).obj A) h
    unfold ψ
    rw [← l, ← k]
    exact d
  rw [eq, Category.assoc, skyscraperIso_π, Category.assoc]
  exact congrArg (r ≫ ·) ((pointSmallEtale s).skyscraperPresheafHomEquiv_app_π h _ _)

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. At a geometric point `s` of `T`, the stalk of
the monoid sheaf `A` at `s ≫ f` is isomorphic to the stalk of its inverse image at `s`. The
isomorphism carries the germ map at each étale lift to the unit followed by the germ map at the
base-changed lift. -/
theorem exists_germIso :
    ∃ e : fiberMonoid (s ≫ f) A ≅ fiberMonoid s ((monoidPullback f).obj A),
      ∀ (U : X.Etale) (a : (pointSmallEtale (s ≫ f)).fiber.obj U),
        (pointSmallEtale (s ≫ f)).toPresheafFiber U a A.obj ≫ e.hom =
          ((adjunction f).unit.app A).hom.app (op U) ≫
            (pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj U)
              (liftEquiv s f U a) ((monoidPullback f).obj A).obj := by
  let m := outEquiv s f A _ (𝟙 _)
  have hm : IsIso m := by
    apply isIso_of_coyoneda_map_bijective
    intro M
    suffices (fun h => m ≫ h) = ⇑(outEquiv s f A M) by
      rw [this]
      exact (outEquiv s f A M).bijective
    funext h
    apply (pointSmallEtale (s ≫ f)).presheafFiber_hom_ext
    intro U a
    unfold m
    rw [← Category.assoc, outEquiv_germ, outEquiv_germ]
    simp
  refine ⟨asIso m, fun U a => ?_⟩
  change _ ≫ outEquiv s f A _ (𝟙 _) = _
  rw [outEquiv_germ, Category.comp_id]

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the isomorphism from the stalk of `A` at the
composite geometric point `s ≫ f` to the stalk of its inverse image at `s` induced by the
adjunction-unit generators. -/
def germIso : fiberMonoid (s ≫ f) A ≅ fiberMonoid s ((monoidPullback f).obj A) :=
  (exists_germIso s f A).choose

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. At a geometric point `s` of `T`, the stalk
isomorphism sends the germ of `x` at a lift of `s ≫ f` to the germ of its generator at the
corresponding lift of `s` after base change. -/
theorem germIso_generator (U : X.Etale) (a : (pointSmallEtale (s ≫ f)).fiber.obj U)
    (x : A.obj.obj (op U)) :
    (germIso s f A).hom ((pointSmallEtale (s ≫ f)).toPresheafFiber U a A.obj x) =
      (pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj U)
        (liftEquiv s f U a) ((monoidPullback f).obj A).obj (generator f A U x) :=
  ConcreteCategory.congr_hom ((exists_germIso s f A).choose_spec U a) x

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. At any geometric point `s` of `T`, every germ
of the inverse image of `A` is the germ of a generator at the base change of some étale lift of
`s ≫ f`. -/
theorem exists_generator_germ (b : fiberMonoid s ((monoidPullback f).obj A)) :
    ∃ (U : X.Etale) (a : (pointSmallEtale (s ≫ f)).fiber.obj U) (x : A.obj.obj (op U)),
      (pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj U)
        (liftEquiv s f U a) ((monoidPullback f).obj A).obj (generator f A U x) = b := by
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (germIso s f A).hom).2 b
  obtain ⟨U, a, x, hx⟩ := (pointSmallEtale (s ≫ f)).toPresheafFiber_jointly_surjective
    (P := A.obj) c
  exact ⟨U, a, x, (germIso_generator s f A U a x).symm.trans (hx.symm ▸ hc)⟩

end MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
