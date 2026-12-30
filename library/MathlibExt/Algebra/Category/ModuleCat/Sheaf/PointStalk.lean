/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RingHomInduction.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Biproducts

/-!
# Stalks and skyscraper sheaves of modules at a point of a ringed site

The stalk of a sheaf of modules at a point of a ringed site is a module over the stalk of the sheaf
of rings. The stalk functor is exact and left adjoint to the skyscraper functor, it sends the
structure sheaf to a projective module, and it is compatible with inverse images.
-/

open CategoryTheory Limits Opposite

universe u v₁ u₁ v₂ u₂

public noncomputable section

namespace SheafOfModules

open GrothendieckTopology

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} (Φ : Point.{u} J)
  (R : Sheaf J RingCat.{u})

-- The stalk of a sheaf of rings at a point of a site.
abbrev pointRing : RingCat.{u} := Φ.presheafFiber.obj R.obj

-- The ring homomorphism from the sections over `U` to the stalk of a sheaf of rings at a point,
-- defined by an element of the fibre of `U`.
abbrev pointGerm (U : Cᵒᵖ) (x : Φ.fiber.obj U.unop) : R.obj.obj U →+* pointRing Φ R :=
  (Φ.toPresheafFiber U.unop x R.obj).hom

variable {R}

private theorem pointGerm_map {U V : Cᵒᵖ} (f : U ⟶ V) (y : Φ.fiber.obj V.unop) (r : R.obj.obj U) :
    pointGerm Φ R V y ((R.obj.map f).hom r) =
      pointGerm Φ R U (Φ.fiber.map f.unop y) r :=
  congrArg (fun g => g.hom r) (Φ.toPresheafFiber_w f.unop y R.obj)

-- The skyscraper presheaf of modules with value a module `T` over the stalk of the sheaf of rings:
-- its sections over `U` are the functions from the fibre of `U` to `T`.
@[expose] def skyscraperPresheafOfModules (T : ModuleCat.{u} (pointRing Φ R)) :
    PresheafOfModules.{u} R.obj where
  obj U := ModuleCat.of (R.obj.obj U)
    (∀ x : Φ.fiber.obj U.unop, (ModuleCat.restrictScalars (pointGerm Φ R U x)).obj T)
  map {U V} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (R.obj.map f).hom).obj (ModuleCat.of (R.obj.obj V)
      (∀ x : Φ.fiber.obj V.unop, (ModuleCat.restrictScalars (pointGerm Φ R V x)).obj T)))
    { toFun t y := t (Φ.fiber.map f.unop y)
      map_add' _ _ := rfl
      map_smul' r t := by
        funext y
        exact congrArg (fun s : pointRing Φ R => s • (show T from t (Φ.fiber.map f.unop y)))
          (pointGerm_map Φ f y r).symm }
  map_id U := by
    ext t
    funext y
    exact congrArg (show Φ.fiber.obj U.unop → T from t) (by simp)
  map_comp {U V W} f g := by
    ext t
    funext y
    exact congrArg (show Φ.fiber.obj U.unop → T from t) (by simp)

/-- The group of functions to an abelian group is the product of copies of that group. -/
private def piIso (I : Type u) (T : AddCommGrpCat.{u}) :
    AddCommGrpCat.of (I → T) ≅ ∏ᶜ fun _ : I => T :=
  (AddCommGrpCat.HasLimit.productLimitCone (fun _ : I => T)).isLimit.conePointUniqueUpToIso
    (limit.isLimit _)

private theorem piIso_hom_π (I : Type u) (T : AddCommGrpCat.{u}) (i : I) :
    (piIso I T).hom ≫ Pi.π (fun _ : I => T) i =
      AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : I => T) i) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (limit.isLimit (Discrete.functor fun _ : I => T)) ⟨i⟩

set_option backward.isDefEq.respectTransparency false in
/-- The underlying presheaf of abelian groups of the skyscraper presheaf of modules is the
skyscraper presheaf of the underlying abelian group. -/
private def skyscraperPresheafOfModulesIso (T : ModuleCat.{u} (pointRing Φ R)) :
    (skyscraperPresheafOfModules Φ T).presheaf ≅
      Φ.skyscraperPresheaf ((forget₂ _ AddCommGrpCat.{u}).obj T) :=
  let A := (forget₂ _ AddCommGrpCat.{u}).obj T
  NatIso.ofComponents (fun U => piIso (Φ.fiber.obj U.unop) A) (by
    intro U V f
    apply Limits.Pi.hom_ext
    intro y
    have h : (Φ.skyscraperPresheaf A).map f ≫ Pi.π (fun _ : Φ.fiber.obj V.unop => A) y =
        Pi.π (fun _ : Φ.fiber.obj U.unop => A) (Φ.fiber.map f.unop y) := by
      simp
    have h₁ : (skyscraperPresheafOfModules Φ T).presheaf.map f ≫
        AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : Φ.fiber.obj V.unop => A) y) =
          AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : Φ.fiber.obj U.unop => A)
            (Φ.fiber.map f.unop y)) := rfl
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg ((skyscraperPresheafOfModules Φ T).presheaf.map f ≫ ·)
      (piIso_hom_π _ A y)).trans ?_
    exact h₁.trans ((piIso_hom_π _ A _).symm.trans (congrArg ((piIso _ A).hom ≫ ·) h.symm)))

-- The skyscraper sheaf of modules with value a module over the stalk of the sheaf of rings.
@[expose] def skyscraperModule (T : ModuleCat.{u} (pointRing Φ R)) : SheafOfModules.{u} R where
  val := skyscraperPresheafOfModules Φ T
  isSheaf := by
    exact (Presheaf.isSheaf_of_iso_iff (skyscraperPresheafOfModulesIso Φ T)).2
      (Φ.isSheaf_skyscraperPresheaf _)

-- The functor that sends a module over the stalk of the sheaf of rings at a point to its skyscraper
-- sheaf of modules.
@[expose] def skyscraperModuleFunctor : ModuleCat.{u} (pointRing Φ R) ⥤ SheafOfModules.{u} R where
  obj T := skyscraperModule Φ T
  map {T T'} g :=
    { val :=
      { app U := ModuleCat.ofHom
          (X := ∀ x : Φ.fiber.obj U.unop, (ModuleCat.restrictScalars (pointGerm Φ R U x)).obj T)
          (Y := ∀ x : Φ.fiber.obj U.unop, (ModuleCat.restrictScalars (pointGerm Φ R U x)).obj T')
          (LinearMap.pi fun x =>
            ((ModuleCat.restrictScalars (pointGerm Φ R U x)).map g).hom ∘ₗ LinearMap.proj x)
        naturality _ := rfl } }
  map_id _ := rfl
  map_comp _ _ := rfl

section stalk

variable [LocallySmall.{u} C]

/-- Maps from a presheaf of modules to a skyscraper presheaf of modules are compatible families of
maps on the neighbourhoods of the point. -/
private def homSkyscraperEquiv (M : PresheafOfModules.{u} R.obj)
    (T : ModuleCat.{u} (pointRing Φ R)) :
    ((PresheafOfModules.pushforward₀ (Functor.Elements.π Φ.fiber) R.obj).obj M ⟶
      (PresheafOfModules.constFunctor (Φ.presheafFiberCocone R.obj)).obj T) ≃
        (M ⟶ skyscraperPresheafOfModules Φ T) where
  toFun ψ :=
    { app U := ModuleCat.ofHom
        (Y := ∀ x : Φ.fiber.obj U.unop, (ModuleCat.restrictScalars (pointGerm Φ R U x)).obj T)
        (LinearMap.pi fun x => (ψ.app (op (Φ.fiber.elementsMk U.unop x))).hom)
      naturality {U V} f := by
        ext m
        funext y
        exact PresheafOfModules.naturality_apply ψ
          (X := op (Φ.fiber.elementsMk U.unop (Φ.fiber.map f.unop y)))
          (Y := op (Φ.fiber.elementsMk V.unop y))
          (Functor.Elements.homMk f.unop rfl).op m }
  invFun φ :=
    { app W := ModuleCat.ofHom (X := M.obj (op W.unop.1))
        (Y := (ModuleCat.restrictScalars (pointGerm Φ R (op W.unop.1) W.unop.2)).obj T)
        (LinearMap.proj
        (φ := fun x : Φ.fiber.obj W.unop.1 =>
          (ModuleCat.restrictScalars (pointGerm Φ R (op W.unop.1) x)).obj T) W.unop.2 ∘ₗ
            (φ.app (op W.unop.1)).hom)
      naturality {V W} f := by
        ext m
        exact (congrFun (PresheafOfModules.naturality_apply φ f.unop.hom.op m) W.unop.2).trans
          (congrArg (show Φ.fiber.obj V.unop.1 → T from (φ.app (op V.unop.1)).hom m)
            f.unop.map_val) }
  left_inv ψ := rfl
  right_inv φ := rfl

-- The stalk of sheaves of modules at a point of a site, as a functor to modules over the stalk of
-- the sheaf of rings.
abbrev stalkFunctor : SheafOfModules.{u} R ⥤ ModuleCat.{u} (pointRing Φ R) :=
  forget R ⋙ PresheafOfModules.pushforward₀ (Functor.Elements.π Φ.fiber) R.obj ⋙
    PresheafOfModules.colimitFunctor (Φ.isColimitPresheafFiberCocone R.obj)

-- The stalk functor on sheaves of modules at a point of a ringed site is left adjoint to the
-- functor that sends a module over the stalk of the sheaf of rings to its skyscraper sheaf of
-- modules.
def stalkSkyscraperAdjunction : stalkFunctor Φ (R := R) ⊣ skyscraperModuleFunctor Φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv M T := (((PresheafOfModules.colimitAdjunction
        (Φ.isColimitPresheafFiberCocone R.obj)).homEquiv _ T).trans
          (homSkyscraperEquiv Φ M.val T)).trans
            ((fullyFaithfulForget R).homEquiv (Y := skyscraperModule Φ T)).symm
      homEquiv_naturality_left_symm {M M' T} f g :=
        (PresheafOfModules.colimitAdjunction
          (Φ.isColimitPresheafFiberCocone R.obj)).homEquiv_naturality_left_symm
            ((PresheafOfModules.pushforward₀ (Functor.Elements.π Φ.fiber) R.obj).map f.val)
              ((homSkyscraperEquiv Φ M'.val T).symm g.val)
      homEquiv_naturality_right {M T T'} f g := by
        apply SheafOfModules.hom_ext
        exact congrArg (homSkyscraperEquiv Φ M.val T') ((PresheafOfModules.colimitAdjunction
          (Φ.isColimitPresheafFiberCocone R.obj)).homEquiv_naturality_right f g) }

instance isLeftAdjoint_stalkFunctor : (stalkFunctor Φ (R := R)).IsLeftAdjoint :=
  (stalkSkyscraperAdjunction Φ).isLeftAdjoint

-- The stalk of the structure sheaf at a point of a ringed site is a projective module over the
-- stalk of the sheaf of rings.
theorem projective_stalkFunctor_unit : Projective ((stalkFunctor Φ).obj (unit R)) where
  factors {T' T} f g _ := by
    have hg : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).1 inferInstance
    let adj := stalkSkyscraperAdjunction Φ (R := R)
    let s := unitHomEquiv _ (adj.homEquiv _ _ f)
    let v (U : Cᵒᵖ) (x : Φ.fiber.obj U.unop) : T := (show Φ.fiber.obj U.unop → T from s.val U) x
    have hs {U V : Cᵒᵖ} (a : U ⟶ V) (y : Φ.fiber.obj V.unop) :
        v V y = v U (Φ.fiber.map a.unop y) := (congrFun (s.property a) y).symm
    have hv {U V : Cᵒᵖ} (x : Φ.fiber.obj U.unop) (y : Φ.fiber.obj V.unop) : v U x = v V y := by
      obtain ⟨W, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs
        (Φ.fiber.elementsMk U.unop x) (Φ.fiber.elementsMk V.unop y)
      have ha : v (op W.obj) W.val = v U x :=
        (hs (U := U) (V := op W.obj) a.hom.op W.val).trans (congrArg (v U) a.map_val)
      have hb : v (op W.obj) W.val = v V y :=
        (hs (U := V) (V := op W.obj) b.hom.op W.val).trans (congrArg (v V) b.map_val)
      exact ha.symm.trans hb
    obtain ⟨E⟩ := (IsCofiltered.nonempty : Nonempty Φ.fiber.Elements)
    obtain ⟨t, ht⟩ := hg (v (op E.obj) E.val)
    let s' : ((skyscraperModuleFunctor Φ).obj T').sections :=
      ⟨fun U => (fun _ => t : Φ.fiber.obj U.unop → T'), fun _ => rfl⟩
    refine ⟨(adj.homEquiv _ _).symm ((unitHomEquiv _).symm s'), (adj.homEquiv _ _).injective ?_⟩
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply (unitHomEquiv _).injective
    rw [unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
    apply Subtype.ext
    funext U x
    exact ht.trans (hv _ _)

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

instance preservesFiniteLimits_stalkFunctor : PreservesFiniteLimits (stalkFunctor Φ (R := R)) := by
  have : PreservesFiniteLimits (stalkFunctor Φ (R := R) ⋙
      forget₂ (ModuleCat.{u} (pointRing Φ R)) AddCommGrpCat.{u}) :=
    (comp_preservesFiniteLimits (toSheaf R) Φ.sheafFiber :
      PreservesFiniteLimits (toSheaf R ⋙ Φ.sheafFiber))
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{u} (pointRing Φ R)) AddCommGrpCat.{u})

instance additive_stalkFunctor : (stalkFunctor Φ (R := R)).Additive :=
  Functor.additive_of_preserves_binary_products _

end stalk

section pullback

variable [LocallySmall.{u} C] {D : Type u₂} [Category.{v₂} D] [LocallySmall.{u} D]
  {K : GrothendieckTopology D} {F : C ⥤ D} [Functor.IsContinuous F J K]
  {R' : Sheaf K RingCat.{u}} (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R')
  {Ψ : Point.{u} K} {Φ} (β : Φ.fiber ≅ F ⋙ Ψ.fiber)

-- Let `φ` be a morphism from a sheaf of rings `R` to the direct image of a sheaf of rings `R'`
-- along a continuous functor `F` between sites, and let `Φ` and `Ψ` be points of the source and of
-- the target of `F` such that the fibre functor of `Φ` is the composition of `F` with the fibre
-- functor of `Ψ`. This is the ring homomorphism from the stalk of `R` at `Φ` to the stalk of `R'`
-- at `Ψ` that `φ` induces.
def pointRingMap : pointRing Φ R ⟶ pointRing Ψ R' :=
  Φ.presheafFiberDesc (fun U x => φ.hom.app (op U) ≫
    Ψ.toPresheafFiber (F.obj U) (β.hom.app U x) R'.obj) (by
      intro U V f x
      have h₁ := φ.hom.naturality f.op
      have h₂ := Ψ.toPresheafFiber_w (F.map f) (β.hom.app U x) R'.obj
      have h₃ : Ψ.fiber.map (F.map f) (β.hom.app U x) = β.hom.app V (Φ.fiber.map f x) :=
        (congrArg (fun g => g x) (β.hom.naturality f)).symm
      rw [h₃] at h₂
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
        ((Category.assoc _ _ _).trans (congrArg (φ.hom.app (op V) ≫ ·) h₂))))

omit [LocallySmall.{u} C] [LocallySmall.{u} D] in
theorem toPresheafFiber_pointRingMap (U : C) (x : Φ.fiber.obj U) :
    Φ.toPresheafFiber U x R.obj ≫ pointRingMap φ β =
      φ.hom.app (op U) ≫ Ψ.toPresheafFiber (F.obj U) (β.hom.app U x) R'.obj :=
  Φ.toPresheafFiber_presheafFiberDesc _ _ U x

omit [LocallySmall.{u} C] [LocallySmall.{u} D] in
private theorem pointRingMap_germ (U : Cᵒᵖ) (x : Φ.fiber.obj U.unop) (r : R.obj.obj U) :
    (pointRingMap φ β).hom (pointGerm Φ R U x r) =
      pointGerm Ψ R' (op (F.obj U.unop)) (β.hom.app U.unop x) ((φ.hom.app U).hom r) :=
  congrArg (fun g => g.hom r) (toPresheafFiber_pointRingMap φ β U.unop x)

/-- The sections over `U` of the pushforward of a skyscraper sheaf of modules. -/
private def skyscraperPushforwardEquiv (T : ModuleCat.{u} (pointRing Ψ R')) (U : Cᵒᵖ) :
    ((ModuleCat.restrictScalars (φ.hom.app U).hom).obj
      (ModuleCat.of (R'.obj.obj (op (F.obj U.unop))) (∀ x : Ψ.fiber.obj (F.obj U.unop),
        (ModuleCat.restrictScalars (pointGerm Ψ R' (op (F.obj U.unop)) x)).obj T)))
      ≃ₗ[R.obj.obj U] (∀ x : Φ.fiber.obj U.unop, (ModuleCat.restrictScalars (pointGerm Φ R U x)).obj
        ((ModuleCat.restrictScalars (pointRingMap φ β).hom).obj T)) where
  toFun t x := (show Ψ.fiber.obj (F.obj U.unop) → T from t) (β.hom.app U.unop x)
  invFun t x := (show Φ.fiber.obj U.unop → T from t) (β.inv.app U.unop x)
  map_add' _ _ := rfl
  map_smul' r t := by
    funext x
    exact congrArg (fun s : pointRing Ψ R' =>
      s • (show T from (show Ψ.fiber.obj (F.obj U.unop) → T from t) (β.hom.app U.unop x)))
        (pointRingMap_germ φ β U x r).symm
  left_inv t := by
    funext x
    exact congrArg (show Ψ.fiber.obj (F.obj U.unop) → T from t)
      (congrArg (fun g => g x) (β.inv_hom_id_app U.unop))
  right_inv t := by
    funext x
    exact congrArg (show Φ.fiber.obj U.unop → T from t)
      (congrArg (fun g => g x) (β.hom_inv_id_app U.unop))

/-- The pushforward of a skyscraper sheaf of modules is a skyscraper sheaf of modules. -/
private def skyscraperCompPushforwardIso :
    skyscraperModuleFunctor Ψ ⋙ pushforward φ ≅
      ModuleCat.restrictScalars (pointRingMap φ β).hom ⋙ skyscraperModuleFunctor Φ :=
  NatIso.ofComponents (fun T => (fullyFaithfulForget R).preimageIso
    (X := (pushforward φ).obj (skyscraperModule Ψ T))
    (Y := skyscraperModule Φ ((ModuleCat.restrictScalars (pointRingMap φ β).hom).obj T))
    (PresheafOfModules.isoMk (fun U => (skyscraperPushforwardEquiv φ β T U).toModuleIso) (by
      intro U V f
      ext t
      funext y
      exact congrArg (show Ψ.fiber.obj (F.obj U.unop) → T from t)
        (congrArg (fun g => g y) (β.hom.naturality f.unop)).symm))) (by
    intro T T' g
    apply SheafOfModules.hom_ext
    ext U t
    rfl)

variable [(pushforward.{u} φ).IsRightAdjoint]

-- Let `φ` be a morphism from a sheaf of rings `R` to the direct image of a sheaf of rings `R'`
-- along a continuous functor `F` between sites, and let `Φ` and `Ψ` be points of the source and of
-- the target of `F` such that the fibre functor of `Φ` is the composition of `F` with the fibre
-- functor of `Ψ`. The stalk at `Ψ` of the inverse image of a sheaf of modules `M` over `R` is the
-- extension of scalars of the stalk of `M` at `Φ` along the induced homomorphism of stalks.
def pullbackCompStalkIso :
    pullback φ ⋙ stalkFunctor Ψ ≅
      stalkFunctor Φ ⋙ ModuleCat.induceScalars.{u, u, u} (pointRingMap φ β).hom :=
  Adjunction.leftAdjointUniq
    ((pullbackPushforwardAdjunction φ).comp (stalkSkyscraperAdjunction Ψ))
    (((stalkSkyscraperAdjunction Φ).comp (ModuleCat.induceRestrictScalarsAdj.{u, u, u}
      (pointRingMap φ β).hom)).ofNatIsoRight (skyscraperCompPushforwardIso φ β).symm)

end pullback

end SheafOfModules
