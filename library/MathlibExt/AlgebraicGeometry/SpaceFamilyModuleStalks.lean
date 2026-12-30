/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceFamilyPullbackResolution
import MathlibExt.AlgebraicGeometry.SpaceFamilyCartesianCharts
import MathlibExt.AlgebraicGeometry.AffineCoefficientModules
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Stalk tests for pullback along changes of family test

We take the scalar action on the filtered colimit using a small final model of the
pointed objects, and compute the right adjoint as the product over the lifts of a point.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology Opposite
open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AlgebraicSpaceComplexSourceSites ProperSpaceComplexFamilies
open ClassicalComplexesSourceModels SpaceComplexAffinePresentations

noncomputable section
universe u
namespace MathlibExt.AlgebraicGeometry.SpaceFamily

set_option backward.isDefEq.respectTransparency false

namespace Germ
variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C} (p : Point.{u} J)
  (R : Cᵒᵖ ⥤ CommRingCat.{u})

private abbrev model := FinallySmall.fromFilteredFinalModel.{u} p.fiber.Elementsᵒᵖ
private abbrev tests := model p ⋙ (Functor.Elements.π p.fiber).op
private abbrev stalk := p.presheafFiber.obj R
private abbrev forgetRing := forget₂ CommRingCat.{u} RingCat.{u}

private def smallColimit {D : Type (u + 1)} [Category.{u} D] [HasColimitsOfSize.{u, u} D]
    (F : Cᵒᵖ ⥤ D) : IsColimit ((p.presheafFiberCocone F).whisker (model p)) :=
  (Functor.Final.isColimitWhiskerEquiv _ _).symm (p.isColimitPresheafFiberCocone F)

variable (M : PresheafOfModules.{u} (R ⋙ forgetRing))

private abbrev action : Module (stalk p R) ↥(p.presheafFiber.obj M.presheaf) := by
  letI : ∀ i, Module ↥((tests p ⋙ R ⋙ forgetRing).obj i) ↥((tests p ⋙ M.presheaf).obj i) :=
    fun i => (M.obj ((tests p).obj i)).isModule
  exact IsColimit.module (tests p ⋙ R ⋙ forgetRing) (tests p ⋙ M.presheaf)
    (fun a r m => M.map_smul _ _ _) (isColimitOfPreserves forgetRing (smallColimit p R))
    (smallColimit p M.presheaf)

private theorem smul (X : C) (x : p.fiber.obj X) (r : R.obj (op X)) (m : M.obj (op X)) :
    letI := action p R M
    p.toPresheafFiber X x M.presheaf (r • m) =
      p.toPresheafFiber X x R r • p.toPresheafFiber X x M.presheaf m := by
  let : ∀ i, Module ↥((tests p ⋙ R ⋙ forgetRing).obj i) ↥((tests p ⋙ M.presheaf).obj i) :=
    fun i => (M.obj ((tests p).obj i)).isModule
  let d := op (p.fiber.elementsMk X x)
  have := Functor.Final.out (F := model p) d
  obtain ⟨t⟩ := (inferInstance : Nonempty (StructuredArrow d (model p)))
  let z := ((model p).obj t.right).unop
  let a : z.obj ⟶ X := t.hom.unop.1
  have ha : p.fiber.map a z.val = x := t.hom.unop.2
  have h := IsColimit.ι_smul (tests p ⋙ R ⋙ forgetRing) (tests p ⋙ M.presheaf)
    (fun f r m => M.map_smul _ _ _) (isColimitOfPreserves forgetRing (smallColimit p R))
    (smallColimit p M.presheaf) t.right (R.map a.op r) (M.map a.op m)
  let := action p R M
  have eq : p.toPresheafFiber _ z.val M.presheaf (M.presheaf.map a.op (r • m)) =
      p.toPresheafFiber _ z.val R (R.map a.op r) •
        p.toPresheafFiber _ z.val M.presheaf (M.presheaf.map a.op m) := by
    change p.toPresheafFiber _ z.val M.presheaf (M.map a.op (r • m)) = _
    rw [M.map_smul]
    exact h
  simpa only [Point.toPresheafFiber_w_apply, ha] using eq

private theorem pair (r : stalk p R) (m : ↥(p.presheafFiber.obj M.presheaf)) :
    ∃ (X : C) (x : p.fiber.obj X) (s : R.obj (op X)) (n : M.obj (op X)),
      p.toPresheafFiber X x R s = r ∧ p.toPresheafFiber X x M.presheaf n = m := by
  obtain ⟨Y, y, s, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := R) r
  obtain ⟨Z, z, t, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := M.presheaf) m
  obtain ⟨X, a, b, _⟩ :=
    IsCofilteredOrEmpty.cone_objs (p.fiber.elementsMk Y y) (p.fiber.elementsMk Z z)
  refine ⟨X.obj, X.val, R.map a.1.op s, M.presheaf.map b.1.op t, ?_, ?_⟩
  · rw [p.toPresheafFiber_w_apply, show p.fiber.map a.1 X.val = y from a.2]
  · rw [p.toPresheafFiber_w_apply, show p.fiber.map b.1 X.val = z from b.2]

private abbrev obj :=
  letI := action p R M
  ModuleCat.of (stalk p R) ↥(p.presheafFiber.obj M.presheaf)

private def fiber : PresheafOfModules.{u} (R ⋙ forgetRing) ⥤ ModuleCat.{u} (stalk p R) where
  obj M := obj p R M
  map {M N} f := by
    letI := action p R M
    letI := action p R N
    let a : M.presheaf ⟶ N.presheaf := (PresheafOfModules.toPresheaf _).map f
    exact ModuleCat.ofHom {
      __ := (p.presheafFiber.map a).hom
      map_smul' := fun r m => by
        obtain ⟨X, x, s, n, rfl, rfl⟩ := pair p R M r m
        change p.presheafFiber.map a (_ • _) = _ • p.presheafFiber.map a _
        erw [← smul p R M X x s n, p.toPresheafFiber_naturality_apply a X x,
          p.toPresheafFiber_naturality_apply a X x]
        change p.toPresheafFiber X x N.presheaf (f.app (op X) (s • n)) = _
        erw [(f.app (op X)).hom.map_smul, smul p R N X x]
        rfl }
  map_id M := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro m
    exact congr($(p.presheafFiber.map_id M.presheaf) m)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro m
    exact p.presheafFiber.map_comp_apply ((PresheafOfModules.toPresheaf _).map f)
      ((PresheafOfModules.toPresheaf _).map g) m

private abbrev atLift (X : C) (x : p.fiber.obj X) (N : ModuleCat.{u} (stalk p R)) :=
  (ModuleCat.restrictScalars (p.toPresheafFiber X x R).hom).obj N

private abbrev sections (X : C) (N : ModuleCat.{u} (stalk p R)) :=
  ModuleCat.of (R.obj (op X)) ((x : p.fiber.obj X) → atLift p R X x N)

private def skyPre (N : ModuleCat.{u} (stalk p R)) : PresheafOfModules.{u} (R ⋙ forgetRing) where
  obj X := sections p R X.unop N
  map {X Y} a := ModuleCat.ofHom (R := ↥(R.obj X)) (X := ↥(sections p R X.unop N))
    (Y := ↥((ModuleCat.restrictScalars (R.map a).hom).obj (sections p R Y.unop N))) {
    toFun m y := m (p.fiber.map a.unop y)
    map_add' _ _ := rfl
    map_smul' r m := by
      funext y
      change (p.toPresheafFiber X.unop (p.fiber.map a.unop y) R r) •
        (m (p.fiber.map a.unop y) : N) =
        p.toPresheafFiber Y.unop y R (R.map a r) • (m (p.fiber.map a.unop y) : N)
      rw [← p.toPresheafFiber_w_apply]; rfl }
  map_id X := by
    ext m
    funext x
    change (m (p.fiber.map (𝟙 X.unop) x) : N) = m x
    rw [p.fiber.map_id]; rfl
  map_comp {X Y Z} a b := by
    ext m
    funext z
    change (m (p.fiber.map (b.unop ≫ a.unop) z) : N) = m (p.fiber.map a.unop (p.fiber.map b.unop z))
    rw [p.fiber.map_comp]; rfl

private def skyProj (N : ModuleCat.{u} (stalk p R)) (X : C) (x : p.fiber.obj X) :
    (skyPre p R N).presheaf.obj (op X) ⟶ AddCommGrpCat.of N :=
  AddCommGrpCat.ofHom { toFun m := m x, map_zero' := rfl, map_add' _ _ := rfl }

private def skyIso (N : ModuleCat.{u} (stalk p R)) :
    (skyPre p R N).presheaf ≅ p.skyscraperPresheaf (AddCommGrpCat.of N) := by
  let b (X : C) := Fan.mk ((skyPre p R N).presheaf.obj (op X)) (skyProj p R N X)
  have hb (X : C) : IsLimit (b X) := by
    refine Fan.IsLimit.mk (b X) (fun s => AddCommGrpCat.ofHom {
      toFun := fun y x => s.proj x y
      map_zero' := by funext x; exact map_zero (s.proj x).hom
      map_add' := by intro a b; funext x; exact map_add (s.proj x).hom a b }) ?_ ?_
    · intro s x
      rfl
    · intro s a h
      ext m
      funext x
      exact congr($(h x) m)
  let e (X : C) := (hb X).conePointUniqueUpToIso (limit.isLimit _)
  refine NatIso.ofComponents (fun X => e X.unop) ?_
  intro X Y a
  apply Pi.hom_ext
  intro y
  have w (Z : C) (z : p.fiber.obj Z) : (e Z).hom ≫ Pi.π _ z = skyProj p R N Z z :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk z)
  erw [Category.assoc, Category.assoc, w Y.unop y, Point.skyscraperPresheafFunctor_obj_map,
    Pi.map'_comp_π, Category.comp_id, w X.unop (p.fiber.map a.unop y)]
  rfl

variable {M} {N : ModuleCat.{u} (stalk p R)}

private def toSky (f : obj p R M ⟶ N) : M ⟶ skyPre p R N where
  app X := ModuleCat.ofHom (R := ↥(R.obj X)) (X := ↥(M.obj X)) (Y := ↥(sections p R X.unop N)) {
    toFun m x := f (p.toPresheafFiber X.unop x M.presheaf m)
    map_add' m n := by
      funext x
      exact (congrArg f.hom (map_add (p.toPresheafFiber X.unop x M.presheaf).hom m n)).trans
        (map_add f.hom _ _)
    map_smul' r m := by
      funext x
      let : Module (stalk p R) (obj p R M) := (obj p R M).isModule
      exact (congrArg f.hom (smul p R M X.unop x r m)).trans (f.hom.map_smul _ _) }
  naturality {X Y} a := by
    ext m
    funext y
    exact congrArg f.hom (p.toPresheafFiber_w_apply a.unop y M.presheaf m)

private def descend (g : M ⟶ skyPre p R N) : p.presheafFiber.obj M.presheaf ⟶ AddCommGrpCat.of N :=
  p.presheafFiberDesc (fun X x => ((PresheafOfModules.toPresheaf _).map g).app (op X) ≫
    skyProj p R N X x) (by
      intro X Y a x
      ext m
      exact congrArg (fun s : sections p R X N => (s x : N))
        (PresheafOfModules.naturality_apply g a.op m))

private theorem desc_germ (g : M ⟶ skyPre p R N) (X : C) (x : p.fiber.obj X) (m : M.obj (op X)) :
    descend p R g (p.toPresheafFiber X x M.presheaf m) = g.app (op X) m x := by
  change (p.toPresheafFiber X x M.presheaf ≫ descend p R g) m = _
  unfold descend
  erw [p.toPresheafFiber_presheafFiberDesc _ _ X x]
  rfl

private def fromSky (g : M ⟶ skyPre p R N) : obj p R M ⟶ N := by
  letI := action p R M
  exact ModuleCat.ofHom {
    __ := (descend p R g).hom
    map_smul' := fun r m => by
      obtain ⟨X, x, s, n, rfl, rfl⟩ := pair p R M r m
      change descend p R g (_ • _) = _ • descend p R g _
      erw [← smul p R M X x s n, desc_germ, desc_germ]
      exact congrArg (fun t : sections p R X N => (t x : N)) ((g.app (op X)).hom.map_smul s n) }

private def skyEquiv (M : PresheafOfModules.{u} (R ⋙ forgetRing)) (N : ModuleCat.{u} (stalk p R)) :
    (obj p R M ⟶ N) ≃ (M ⟶ skyPre p R N) where
  toFun := toSky p R
  invFun := fromSky p R
  left_inv f := by
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro m
    obtain ⟨X, x, n, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := M.presheaf) m
    exact desc_germ p R (toSky p R f) X x n
  right_inv g := by
    ext X m
    funext x
    exact desc_germ p R g X.unop x m

variable (hR : Presheaf.IsSheaf J (R ⋙ forgetRing))

private abbrev ringSheaf : Sheaf J RingCat.{u} := ⟨R ⋙ forgetRing, hR⟩

private abbrev stalkFunctor := SheafOfModules.forget.{u} (ringSheaf R hR) ⋙ fiber p R

private def sky : ModuleCat.{u} (stalk p R) ⥤ SheafOfModules.{u} (ringSheaf R hR) where
  obj N := ⟨skyPre p R N, (Presheaf.isSheaf_of_iso_iff (skyIso p R N)).mpr
    (p.isSheaf_skyscraperPresheaf _)⟩
  map {N N'} g := { val := {
    app X := ModuleCat.ofHom (R := ↥(R.obj X)) (X := ↥(sections p R X.unop N))
      (Y := ↥(sections p R X.unop N')) {
        toFun := fun m x => g (m x)
        map_add' := by intro m n; funext x; exact g.hom.map_add (m x) (n x)
        map_smul' := by
          intro r m
          funext x
          exact g.hom.map_smul (p.toPresheafFiber X.unop x R r) (m x) }
    naturality := fun _ => by ext; rfl } }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def adj : stalkFunctor p R hR ⊣ sky p R hR := by
  let E := fun (M : SheafOfModules.{u} (ringSheaf R hR)) (N : ModuleCat.{u} (stalk p R)) =>
    (skyEquiv p R M.val N).trans
      ((SheafOfModules.fullyFaithfulForget _).homEquiv (X := M) (Y := (sky p R hR).obj N)).symm
  refine Adjunction.mkOfHomEquiv ⟨E, ?_, ?_⟩
  · intro M' M N a g
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro m
    obtain ⟨X, x, n, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := M'.val.presheaf) m
    let b : M'.val.presheaf ⟶ M.val.presheaf := (PresheafOfModules.toPresheaf _).map a.val
    change descend p R (a.val ≫ g.val) (p.toPresheafFiber X x M'.val.presheaf n) =
      descend p R g.val (p.presheafFiber.map b (p.toPresheafFiber X x M'.val.presheaf n))
    erw [desc_germ, p.toPresheafFiber_naturality_apply, desc_germ]
    rfl
  · intro M N N' f g
    ext
    rfl

private instance exactLeft : PreservesFiniteLimits (stalkFunctor p R hR) := by
  let G := forget₂ (ModuleCat.{u} (stalk p R)) AddCommGrpCat
  have : PreservesFiniteLimits (stalkFunctor p R hR ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} (ringSheaf R hR) ⋙
      p.sheafFiber))
  exact preservesFiniteLimits_of_reflects_of_preserves _ G

private instance leftAdjoint : (stalkFunctor p R hR).IsLeftAdjoint := (adj p R hR).isLeftAdjoint

private abbrev freeAdj {E : Type (u + 1)} [Category.{u} E] {K : GrothendieckTopology E}
    (S : Sheaf K RingCat.{u}) [HasSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}] :=
  (PresheafOfModules.freeAdjunction S.obj).comp
    (PresheafOfModules.sheafificationAdjunction.{u} (R := S) (𝟙 _))

private abbrev cover {E : Type (u + 1)} [Category.{u} E] {K : GrothendieckTopology E}
    (S : Sheaf K RingCat.{u}) [HasSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}] :=
  (SheafOfModules.forget.{u} S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)) ⋙
    (PresheafOfModules.toPresheaf S.obj ⋙
      (Functor.whiskeringRight Eᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat)) ⋙
    PresheafOfModules.free S.obj ⋙ PresheafOfModules.sheafification (R := S) (𝟙 S.obj)

private theorem free_projective {E : Type (u + 1)} [Category.{u} E]
    {K : GrothendieckTopology E} (S : Sheaf K RingCat.{u})
    [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {G : E ⥤ C} [G.IsContinuous K J]
    {φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj (ringSheaf R hR)}
    {F : SheafOfModules.{u} S ⥤ SheafOfModules.{u} (ringSheaf R hR)}
    (d : F ⊣ SheafOfModules.pushforward.{u} φ) (M : SheafOfModules.{u} S) :
    Projective ((stalkFunctor p R hR).obj (F.obj ((cover S).obj M))) := by
  let a := ((freeAdj S).comp d).comp (adj p R hR)
  let X := ((SheafOfModules.forget.{u} S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)) ⋙
    PresheafOfModules.toPresheaf S.obj ⋙
      (Functor.whiskeringRight Eᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat)).obj M
  constructor
  intro L N f e he
  obtain ⟨s, hs⟩ := (ModuleCat.epi_iff_surjective e).mp he |>.hasRightInverse
  let H := sky p R hR ⋙ SheafOfModules.pushforward.{u} φ ⋙
    ((SheafOfModules.forget.{u} S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)) ⋙
      PresheafOfModules.toPresheaf S.obj ⋙
      (Functor.whiskeringRight Eᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat))
  let t : H.obj N ⟶ H.obj L := {
    app Z := ↾fun m x => s (m x)
    naturality := fun _ _ _ => rfl }
  have ht : t ≫ H.map e = 𝟙 _ := by
    ext Z m
    funext x
    exact hs (m x)
  refine ⟨(a.homEquiv X L).symm (a.homEquiv X N f ≫ t), ?_⟩
  apply (a.homEquiv X N).injective
  rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc, ht, Category.comp_id]

section Map

variable {D : Type (u + 1)} [Category.{u} D] {K : GrothendieckTopology D}
  (q : Point.{u} K) (S : Dᵒᵖ ⥤ CommRingCat.{u}) (F : D ⥤ C)
  (e : q.fiber ≅ F ⋙ p.fiber) (ρ : S ⟶ F.op ⋙ R)

private def scalar : stalk q S ⟶ stalk p R :=
  q.presheafFiberDesc (fun Z z => ρ.app (op Z) ≫ p.toPresheafFiber (F.obj Z) (e.hom.app Z z) R)
    (by
      intro Z W i z
      have eq : R.map (F.map i).op = (F.op ⋙ R).map i.op := rfl
      rw [← Category.assoc, ρ.naturality, Category.assoc, ← eq, p.toPresheafFiber_w]
      rw [show p.fiber.map (F.map i) (e.hom.app Z z) = e.hom.app W (q.fiber.map i z) from
        (e.hom.naturality_apply i z).symm])

private theorem scalar_germ (Z : D) (z : q.fiber.obj Z) (s : S.obj (op Z)) :
    scalar p R q S F e ρ (q.toPresheafFiber Z z S s) =
      p.toPresheafFiber (F.obj Z) (e.hom.app Z z) R (ρ.app (op Z) s) := by
  change (q.toPresheafFiber Z z S ≫ scalar p R q S F e ρ) s = _
  unfold scalar
  rw [q.toPresheafFiber_presheafFiberDesc _ _ Z z]
  rfl

variable (hS : Presheaf.IsSheaf K (S ⋙ forgetRing)) [F.IsContinuous K J]
  (φ : ringSheaf S hS ⟶ (F.sheafPushforwardContinuous RingCat.{u} K J).obj (ringSheaf R hR))
  (hφ : ∀ Z, φ.hom.app (op Z) = forgetRing.map (ρ.app (op Z)))

include hφ in
private def skyBaseIso (N : ModuleCat.{u} (stalk p R)) (Z : Dᵒᵖ) :
    ((SheafOfModules.pushforward φ).obj ((sky p R hR).obj N)).val.obj Z ≅
      ((sky q S hS).obj
        ((ModuleCat.restrictScalars (scalar p R q S F e ρ).hom).obj N)).val.obj Z := by
  let A := ((SheafOfModules.pushforward φ).obj ((sky p R hR).obj N)).val.obj Z
  let B := ((sky q S hS).obj
    ((ModuleCat.restrictScalars (scalar p R q S F e ρ).hom).obj N)).val.obj Z
  let l : A →ₗ[↥(S.obj Z)] B := {
    toFun := fun m z => m (e.hom.app Z.unop z)
    map_add' := by intros; rfl
    map_smul' := by
      intro s m
      funext z
      change p.toPresheafFiber (F.obj Z.unop) (e.hom.app Z.unop z) R (φ.hom.app Z s) •
        (m (e.hom.app Z.unop z) : N) = scalar p R q S F e ρ (q.toPresheafFiber Z.unop z S s) •
          (m (e.hom.app Z.unop z) : N)
      rw [scalar_germ]
      erw [hφ Z.unop]
      rfl }
  exact (LinearEquiv.ofBijective l ⟨by
      intro x y h
      funext z
      obtain ⟨w, rfl⟩ := (e.app Z.unop).toEquiv.surjective z
      exact congrFun h w,
    by
      intro m
      refine ⟨fun z => m (e.inv.app Z.unop z), ?_⟩
      funext z
      exact congrArg (fun w => (m w : N)) (congr($(e.hom_inv_id_app Z.unop) z))⟩).toModuleIso

include hφ in
private def skyBase : sky p R hR ⋙ SheafOfModules.pushforward φ ≅
    ModuleCat.restrictScalars (scalar p R q S F e ρ).hom ⋙ sky q S hS := by
  refine NatIso.ofComponents (fun N => (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (skyBaseIso p R hR q S F e ρ hS φ hφ N) ?_)) ?_
  · intro X Y i
    ext m
    funext y
    exact congrArg (fun w => (m w : N)) (e.hom.naturality_apply i.unop y).symm
  · intro N N' g
    ext
    rfl

end Map

end Germ

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
  (P : PullbackSystem.{u}) (L : EtalePullbackSystem O) (R : ChartRestrictionSystem O)
  {D : ProperSpaceSituation.{u}} {T T' : FamilyTest D}

private abbrev schemeRing (S : Scheme.{u}) :=
  (Scheme.Etale.forget S ⋙ Over.forget S).op ⋙ Scheme.Γ

private structure Geometric (S : Scheme.{u}) where
  k : Type u
  [field : Field k]
  [closed : IsSepClosed k]
  map : Spec (CommRingCat.of k) ⟶ S

attribute [instance] Geometric.field Geometric.closed

private abbrev Geometric.point {S : Scheme.{u}} (s : Geometric S) := Scheme.pointSmallEtale s.map
private abbrev Geometric.fiber (O : ∀ S : Scheme.{u}, EtaleStructureSource S)
    {S : Scheme.{u}} (s : Geometric S) :
    EtaleModules O S ⥤ ModuleCat.{u} (Germ.stalk s.point (schemeRing S)) :=
  Germ.stalkFunctor s.point (schemeRing S) (O S).isSheaf

omit [SourceTheory.{u}] in
private theorem detect_scheme (S : Scheme.{u}) {M N : EtaleModules O S} (a : M ⟶ N)
    (h : ∀ s : Geometric S, IsIso ((s.fiber O).map a)) : IsIso a := by
  rw [← isIso_iff_of_reflects_iso a (SheafOfModules.toSheaf (etaleStructureRing O S)),
    ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms
      AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨_, ⟨x⟩⟩
  let k := SeparableClosure (S.residueField x)
  let s : Geometric S := {
    k := k
    map := (Scheme.SpecToEquivOfField k S).invFun
      ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) k)⟩ }
  exact (forget₂ (ModuleCat (Germ.stalk s.point (schemeRing S))) AddCommGrpCat).map_isIso
    ((s.fiber O).map a)

set_option maxHeartbeats 800000 in
-- The exactness and detection instances expand both forgetful functors on module sheaves.
/-- Given an étale structure sheaf, test on the small étale site of `S` at all
separably closed field points in universe `u`. -/
public def schemeTests (O : ∀ S : Scheme.{u}, EtaleStructureSource S) (S : Scheme.{u}) :
    Tests.{u} (EtaleModules O S) where
  index := Geometric S
  ring s := Germ.stalk s.point (schemeRing S)
  fiber s := s.fiber O
  additive s := by
    let F := Germ.stalkFunctor s.point (schemeRing S) (O S).isSheaf
    exact Functor.additive_of_preserves_binary_products F
  limits s := Germ.exactLeft _ _ _
  colimits s := by
    have := Germ.leftAdjoint s.point (schemeRing S) (O S).isSheaf
    exact inferInstanceAs (PreservesColimitsOfSize.{u,u}
      (Germ.stalkFunctor s.point (schemeRing S) (O S).isSheaf))
  detect := fun _ _ a => detect_scheme S a
  cover := Germ.cover (etaleStructureRing O S)
  counit := (Germ.freeAdj (etaleStructureRing O S)).counit
  epi _ := by unfold Germ.freeAdj; infer_instance
  projective M s := Germ.free_projective s.point (schemeRing S) (O S).isSheaf
    (etaleStructureRing O S) (G := 𝟭 S.Etale) (φ := 𝟙 (etaleStructureRing O S))
    (F := 𝟭 (EtaleModules O S))
    ((Adjunction.id (C := EtaleModules O S)).ofNatIsoRight
      (SheafOfModules.pushforwardId (etaleStructureRing O S)).symm) M

set_option maxHeartbeats 800000 in
-- The test functors compose exact restrictions with the stalk functors on chart sites.
/-- In the given source theory, restrict modules to every étale chart of `X` using `R`
and take stalks at all separably closed field points in universe `u` on the chart. -/
public def spaceTests (R : ChartRestrictionSystem O) (X : SourceSpace.{u}) :
    Tests.{u} (Modules X) where
  index := Σ V : EtaleChart X, Geometric V.scheme
  ring s := Germ.stalk s.2.point (schemeRing s.1.scheme)
  fiber s := chartModuleRestriction (R.chart X s.1) ⋙ s.2.fiber O
  additive s := by
    have ha : (s.2.fiber O).Additive := (schemeTests O s.1.scheme).additive s.2
    infer_instance
  limits s := by
    have hl : PreservesFiniteLimits (s.2.fiber O) := (schemeTests O s.1.scheme).limits s.2
    infer_instance
  colimits s := by
    obtain ⟨G, c, φ, ⟨a⟩⟩ := restriction_adjoint (R.chart X s.1)
    have := a.isLeftAdjoint
    have hc : PreservesColimitsOfSize.{u,u} (s.2.fiber O) := (schemeTests O s.1.scheme).colimits s.2
    infer_instance
  detect := fun _ _ g hg => detect_restriction R g fun V => detect_scheme V.scheme _ fun s =>
    hg ⟨V, s⟩
  cover := Germ.cover (structureRing X)
  counit := (Germ.freeAdj (structureRing X)).counit
  epi _ := by unfold Germ.freeAdj; infer_instance
  projective M s := by
    obtain ⟨G, c, φ, ⟨a⟩⟩ := restriction_adjoint (R.chart X s.1)
    exact Germ.free_projective s.2.point (schemeRing s.1.scheme) (O s.1.scheme).isSheaf
      (structureRing X) (G := G) (φ := φ) a M

/-- In the given source theory, exact chart restriction sends cochain complexes good
for `spaceTests` to complexes good for `schemeTests`. -/
public theorem good_restrict {X : SourceSpace.{u}} (U : EtaleChart X)
    (K : CochainComplex (Modules X) ℤ) (hK : (spaceTests R X).Good K) :
    (schemeTests O U.scheme).Good (((chartModuleRestriction (R.chart X U)).mapHomologicalComplex
      (.up ℤ)).obj K) := by
  exact fun s => hK ⟨U, s⟩

section Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (s : Geometric X)

private def Geometric.image : Geometric Y := {
  k := s.k
  map := s.map ≫ f }

set_option maxHeartbeats 1000000 in
-- Naturality of the lift equivalences compares the underlying over-category morphisms.
private def lifts : (s.image f).point.fiber ≅ etaleBaseChange f ⋙ s.point.fiber :=
  NatIso.ofComponents (fun (U : Y.Etale) => ((Over.mapPullbackAdj f).homEquiv (Over.mk s.map)
    ((Scheme.Etale.forget Y).obj U)).toIso) (by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro a
      exact (Over.mapPullbackAdj f).homEquiv_naturality_right (X := Over.mk s.map) a
        ((Scheme.Etale.forget Y).map i))

private def schemeMap : schemeRing Y ⟶ (etaleBaseChange f).op ⋙ schemeRing X where
  app U := Scheme.Γ.map (pullback.fst U.unop.hom f).op
  naturality U V i := by
    have w : ((etaleBaseChange f).map i.unop).left ≫ pullback.fst U.unop.hom f =
        pullback.fst V.unop.hom f ≫ i.unop.left := pullback.lift_fst ..
    change Scheme.Γ.map i.unop.left.op ≫ Scheme.Γ.map (pullback.fst V.unop.hom f).op =
      Scheme.Γ.map (pullback.fst U.unop.hom f).op ≫
        Scheme.Γ.map ((etaleBaseChange f).map i.unop).left.op
    rw [← Scheme.Γ.map_comp, ← Scheme.Γ.map_comp, ← op_comp, ← op_comp, w]

private abbrev germMap := Germ.scalar s.point (schemeRing X) (s.image f).point (schemeRing Y)
  (etaleBaseChange f) (lifts f s) (schemeMap f)

omit [SourceTheory.{u}] in
private theorem compare_scalar :
    Nonempty (etaleModulePullback (L.ringed f) ⋙ s.fiber O ≅
      (s.image f).fiber O ⋙ ModuleCat.extendScalars (germMap f s).hom) := by
  have := (L.ringed f).continuous
  let i := Germ.skyBase s.point (schemeRing X) (O X).isSheaf (s.image f).point (schemeRing Y)
    (etaleBaseChange f) (lifts f s) (schemeMap f) (O Y).isSheaf
    (L.ringed f).ringMap (L.ringed f).ringMap_eq
  let a := (EtaleComplexesPullbackCoherence.etalePullPushAdjunction (L.ringed f)).comp
    (Germ.adj s.point (schemeRing X) (O X).isSheaf)
  let b := (Germ.adj (s.image f).point (schemeRing Y) (O Y).isSheaf).comp
    (ModuleCat.extendRestrictScalarsAdj.{u,u,u} (germMap f s).hom)
  exact ⟨Adjunction.leftAdjointUniq (a.ofNatIsoRight i) b⟩

section Etale
variable [Etale f]

private abbrev post : X.Etale ⥤ Y.Etale :=
  MorphismProperty.Over.map ⊤ (show Etale f by infer_instance)

private def postLift (Z : X.Etale) (x : s.point.fiber.obj Z) :
    (s.image f).point.fiber.obj ((post f).obj Z) :=
  (Over.map f).map (show Over.mk s.map ⟶ (Scheme.Etale.forget X).obj Z from x)

private def back : Germ.stalk s.point (schemeRing X) ⟶
    Germ.stalk (s.image f).point (schemeRing Y) :=
  s.point.presheafFiberDesc (fun Z x => (s.image f).point.toPresheafFiber
    ((post f).obj Z) (postLift f s Z x) (schemeRing Y)) (by
      intro Z W a z
      have w : (s.image f).point.fiber.map ((post f).map a) (postLift f s Z z) =
          postLift f s W (s.point.fiber.map a z) := by
        exact ((Over.map f).map_comp (show Over.mk s.map ⟶ (Scheme.Etale.forget X).obj Z from z)
          ((Scheme.Etale.forget X).map a)).symm
      rw [← w]
      exact (s.image f).point.toPresheafFiber_w ((post f).map a) (postLift f s Z z) (schemeRing Y))

omit [SourceTheory.{u}] in
private theorem back_germ (Z : X.Etale) (z : s.point.fiber.obj Z) :
    s.point.toPresheafFiber Z z (schemeRing X) ≫ back f s =
      (s.image f).point.toPresheafFiber ((post f).obj Z) (postLift f s Z z) (schemeRing Y) := by
  unfold back
  rw [s.point.toPresheafFiber_presheafFiberDesc _ _ Z z]

set_option maxHeartbeats 1200000 in
-- Both inverse identities unfold the action of pullback on lifts at the geometric point.
omit [SourceTheory.{u}] in
private theorem germ_iso : IsIso (germMap f s) := by
  have base (W : Y.Etale) (w : (s.image f).point.fiber.obj W) :
      (s.image f).point.toPresheafFiber W w (schemeRing Y) ≫ germMap f s =
        Scheme.Γ.map (pullback.fst W.hom f).op ≫ s.point.toPresheafFiber
          ((etaleBaseChange f).obj W) ((lifts f s).hom.app W w) (schemeRing X) := by
    unfold germMap Germ.scalar
    rw [(s.image f).point.toPresheafFiber_presheafFiberDesc _ _ W w]
    rfl
  refine ⟨⟨back f s, ?_, ?_⟩⟩
  · apply (s.image f).point.presheafFiber_hom_ext
    intro W w
    let Z := (etaleBaseChange f).obj W
    let z := (lifts f s).hom.app W w
    let a : (post f).obj Z ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom f)
      pullback.condition
    have hw : (s.image f).point.fiber.map a (postLift f s Z z) = w := by
      let d := Over.mapPullbackAdj f
      let T := (Scheme.Etale.forget Y).obj W
      have hh := (d.homEquiv_counit (Over.mk s.map) T (d.homEquiv (Over.mk s.map) T w)).symm.trans
        ((d.homEquiv (Over.mk s.map) T).symm_apply_apply w)
      exact hh
    rw [← Category.assoc, base, Category.assoc, back_germ, Category.comp_id]
    exact ((s.image f).point.toPresheafFiber_w a (postLift f s Z z) (schemeRing Y)).trans
      (congrArg (fun u => (s.image f).point.toPresheafFiber W u (schemeRing Y)) hw)
  · apply s.point.presheafFiber_hom_ext
    intro Z z
    let W := (post f).obj Z
    let w := postLift f s Z z
    let d := Over.mapPullbackAdj f
    let T := (Scheme.Etale.forget X).obj Z
    let a : Z ⟶ (etaleBaseChange f).obj W := MorphismProperty.Over.homMk
      (d.unit.app T).left (Over.w (d.unit.app T))
    have hz : s.point.fiber.map a z = (lifts f s).hom.app W w := by
      have nat {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] {P : A ⥤ B} {Q : B ⥤ A}
          (b : P ⊣ Q) {U V : A} (i : U ⟶ V) : i ≫ b.unit.app V = b.homEquiv U _ (P.map i) := by
        rw [b.homEquiv_unit]
        exact b.unit.naturality i
      exact nat d (show Over.mk s.map ⟶ T from z)
    rw [← Category.assoc, back_germ, Category.comp_id]
    refine (base W w).trans ?_
    have hz' := (s.point.toPresheafFiber_w a z (schemeRing X)).trans
      (congrArg (fun x => s.point.toPresheafFiber _ x (schemeRing X)) hz)
    refine (congrArg (Scheme.Γ.map (pullback.fst W.hom f).op ≫ ·) hz'.symm).trans ?_
    rw [← Category.assoc]
    have he : Scheme.Γ.map (pullback.fst W.hom f).op ≫ (schemeRing X).map a.op = 𝟙 _ := by
      change Scheme.Γ.map (pullback.fst W.hom f).op ≫ Scheme.Γ.map a.left.op = _
      have eq : a.left ≫ pullback.fst W.hom f = 𝟙 _ := by
        change (Over.Hom.left ((Over.mapPullbackAdj f).unit.app T)) ≫ pullback.fst _ _ = _
        rw [Over.mapPullbackAdj_unit_app]
        exact pullback.lift_fst ..
      erw [← Scheme.Γ.map_comp, ← op_comp, eq]
      exact Scheme.Γ.map_id _
    rw [he, Category.id_comp]

end Etale
end Scheme

section Complex

omit [SourceTheory.{u}]
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

private theorem extend_good {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
    [G.PreservesHomology] (adj : F ⊣ G) (K : CochainComplex A ℤ) (hK : K.IsKProjective) :
    CochainComplex.IsKProjective ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  constructor
  intro L a hL
  let L' := (G.mapHomologicalComplex (.up ℤ)).obj L
  let b : K ⟶ L' := {
    f := fun i => adj.homEquiv (K.X i) (L.X i) (a.f i)
    comm' := fun i j _ => by
      change _ ≫ G.map (L.d i j) = K.d i j ≫ _
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
      exact congrArg (adj.homEquiv _ _) (a.comm i j) }
  have h' : L'.Acyclic := fun i => ((HomologicalComplex.exactAt_iff L i).mp (hL i)).map G
  let c : (F.mapHomologicalComplex (.up ℤ)).obj L' ⟶ L := {
    f := fun i => adj.counit.app (L.X i)
    comm' := fun i j _ => (adj.counit.naturality (L.d i j)).symm }
  have w : (F.mapHomologicalComplex (.up ℤ)).map b ≫ c = a := by
    ext i
    exact (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply (a.f i))
  have t := (F.mapHomotopy (CochainComplex.IsKProjective.homotopyZero b h')).compRight c
  rw [w, Functor.map_zero, zero_comp] at t
  exact ⟨t⟩

private theorem scalar_quasi (S : Tests.{u} A) (T : Tests.{u} B) (F : A ⥤ B) [F.Additive]
    {K M : CochainComplex A ℤ} (a : K ⟶ M) (hK : S.Good K) (hM : S.Good M) (ha : QuasiIso a)
    (c : ∀ i, ∃ j, ∃ G : ModuleCat.{u} (S.ring j) ⥤ ModuleCat.{u} (T.ring i),
      G.Additive ∧ Nonempty (F ⋙ T.fiber i ≅ S.fiber j ⋙ G)) :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map a) := by
  apply T.detect_quasi
  intro i
  obtain ⟨j, G, _, ⟨e⟩⟩ := c i
  let b := ((S.fiber j).mapHomologicalComplex (.up ℤ)).map a
  have hk := hK j
  have hm := hM j
  have hb : QuasiIso b := by unfold b; infer_instance
  have ht := G.homotopyEquivalences_mapHomologicalComplex_map b
    ((CochainComplex.IsKProjective.quasiIso_iff b).mp hb)
  let η := NatIso.mapHomologicalComplex e (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (η.app K) (η.app M)
    (η.hom.naturality a).symm)).mpr (homotopyEquivalences_le_quasiIso _ _ _ ht)

/-- Apply `ModuleCat.restrictScalars_isEquivalence_of_ringEquiv` to the ring isomorphism
underlying an isomorphism of commutative rings. -/
private theorem scalar_equiv {B C : CommRingCat.{u}} (f : B ⟶ C) (hf : IsIso f) :
    (ModuleCat.restrictScalars.{u,u,u} f.hom).IsEquivalence := by
  let b := RingEquiv.ofBijective f.hom ((ConcreteCategory.isIso_iff_bijective f).mp hf)
  exact ModuleCat.restrictScalars_isEquivalence_of_ringEquiv b

end Complex

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

private abbrev chartFiber {X : SourceSpace.{u}} (U : EtaleChart X) (s : Geometric U.scheme) :=
  chartModuleRestriction (R.chart X U) ⋙ s.fiber O

include L in
private theorem restrict_fiber {X : SourceSpace.{u}} {W U : EtaleChart X} (i : W ⟶ U)
    [Etale i.schemeMap] (s : Geometric W.scheme) :
    Nonempty (chartFiber R U (s.image i.schemeMap) ≅
      chartFiber R W s ⋙ ModuleCat.restrictScalars (germMap i.schemeMap s).hom) := by
  let f := germMap i.schemeMap s
  have := scalar_equiv f (germ_iso i.schemeMap s)
  let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} f.hom
  have := a.isEquivalence_left_of_isEquivalence_right
  let j := asIso a.unit
  obtain ⟨u⟩ := restriction_map i L (R.chart X W) (R.chart X U)
  obtain ⟨v⟩ := compare_scalar L i.schemeMap s
  let b := (Functor.isoWhiskerRight u (s.fiber O)) ≪≫
    (Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ v
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ j ≪≫
    Functor.isoWhiskerRight b.symm (ModuleCat.restrictScalars f.hom)⟩

include L in
private theorem compare_space_at (h : T ⟶ T') (a : PullbackChart (familyMap h))
    {U : EtaleChart (familySpace D T)} (i : a.source ⟶ U) [Etale i.schemeMap]
    (s : Geometric a.source.scheme) :
    Nonempty ((P.module (familyMap h)).functor ⋙ chartFiber R U (s.image i.schemeMap) ≅
      chartFiber R a.target (s.image a.schemeMap) ⋙
      ModuleCat.extendScalars (germMap a.schemeMap s).hom ⋙
      ModuleCat.restrictScalars (germMap i.schemeMap s).hom) := by
  obtain ⟨u⟩ := rawChart P L R h a
  obtain ⟨v⟩ := compare_scalar L a.schemeMap s
  obtain ⟨r⟩ := restrict_fiber L R i s
  let b := (Functor.isoWhiskerRight u (s.fiber O)) ≪≫
    (Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ v
  exact ⟨Functor.isoWhiskerLeft _ r ≪≫ Functor.isoWhiskerRight b
    (ModuleCat.restrictScalars (germMap i.schemeMap s).hom)⟩

include L in
private theorem compare_space (h : T ⟶ T') :
    let S := spaceTests R (familySpace D T')
    let B := spaceTests R (familySpace D T)
    ∀ i, ∃ j, ∃ G : ModuleCat.{u} (S.ring j) ⥤ ModuleCat.{u} (B.ring i),
      ∃ _ : G.Additive, Nonempty ((P.module (familyMap h)).functor ⋙ B.fiber i ≅ S.fiber j ⋙ G) ∧
        ∀ K : CochainComplex (ModuleCat.{u} (S.ring j)) ℤ, K.IsKProjective →
          CochainComplex.IsKProjective ((G.mapHomologicalComplex (.up ℤ)).obj K) := by
  intro S B p
  change Σ U : EtaleChart (familySpace D T), Geometric U.scheme at p
  obtain ⟨U, x⟩ := p
  obtain ⟨a, i, hι, w, hw⟩ := chart_refinement h U (x.map default)
  obtain ⟨t, ht, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed i.schemeMap x.map w hw
  let s : Geometric a.source.scheme := { k := x.k, map := t }
  have hx : x = s.image i.schemeMap := by
    cases x
    simp [Geometric.image, s, ht]
  rw [hx]
  let f := germMap i.schemeMap s
  let g := germMap a.schemeMap s
  let F := ModuleCat.extendScalars.{u,u,u} g.hom
  let H := ModuleCat.restrictScalars.{u,u,u} f.hom
  have hf : H.IsEquivalence := scalar_equiv f (germ_iso i.schemeMap s)
  have hg : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  refine ⟨⟨a.target, s.image a.schemeMap⟩, F ⋙ H, inferInstanceAs ((F ⋙ H).Additive),
    compare_space_at P L R h a i s, ?_⟩
  intro K hK
  have h₁ := extend_good (ModuleCat.extendRestrictScalarsAdj.{u,u,u} g.hom) K hK
  let d := H.asEquivalence
  have hi : d.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have hj : d.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact extend_good d.toAdjunction _ h₁

include L in
/-- Given the space and scheme pullbacks and chart restrictions, module pullback along
a change of test preserves goodness of cochain complexes and quasi-isomorphisms between
good complexes, with goodness measured by `spaceTests`. -/
public theorem space_good (h : T ⟶ T') :
    let F := (P.module (familyMap h)).functor.mapHomologicalComplex (.up ℤ)
    let S := spaceTests R (familySpace D T')
    (∀ K, S.Good K → (spaceTests R (familySpace D T)).Good (F.obj K)) ∧
    (∀ K K' (a : K ⟶ K'), S.Good K → S.Good K' → QuasiIso a → QuasiIso (F.map a)) := by
  intro F S
  constructor
  · intro K hK i
    obtain ⟨j, G, _, ⟨e⟩, hG⟩ := compare_space P L R h i
    exact (CochainComplex.isKProjective_iff_of_iso
      ((NatIso.mapHomologicalComplex e (.up ℤ)).app K)).mpr (hG _ (hK j))
  · intro K K' a hK hK' ha
    refine scalar_quasi S (spaceTests R (familySpace D T)) (P.module (familyMap h)).functor
      a hK hK' ha ?_
    intro i
    obtain ⟨j, G, h, e, _⟩ := compare_space P L R h i
    exact ⟨j, G, h, e⟩

omit [SourceTheory.{u}] in
/-- For any scheme map, the given étale module pullback preserves quasi-isomorphisms
between cochain complexes good for `schemeTests`. -/
public theorem scheme_good {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K K' : CochainComplex (EtaleModules O Y) ℤ) (a : K ⟶ K')
    (hK : (schemeTests O Y).Good K) (hK' : (schemeTests O Y).Good K') (ha : QuasiIso a) :
    QuasiIso (((etaleModulePullback (L.ringed f)).mapHomologicalComplex (.up ℤ)).map a) := by
  refine scalar_quasi (schemeTests O Y) (schemeTests O X) (etaleModulePullback (L.ringed f))
    a hK hK' ha ?_
  intro s
  change Geometric X at s
  exact ⟨s.image f, ModuleCat.extendScalars (germMap f s).hom,
    Functor.additive_of_preservesBinaryBiproducts _, compare_scalar L f s⟩

namespace Affine

open scoped AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AffineCoefficientModules
omit [SourceTheory.{u}]

variable {A B : CommRingCat.{u}} (J : AffineEtaleModuleSource O A)
    (M : ModuleCat.{u} A)

private abbrev terminal (A : CommRingCat.{u}) : (Spec A).Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 (Spec A)) (by infer_instance)

private abbrev toTerminal (U : (Spec A).Etale) : U ⟶ terminal A :=
  MorphismProperty.Over.homMk U.hom (Category.comp_id _)

private abbrev coeff (U : (Spec A).Etale) :=
  (Scheme.ΓSpecIso A).inv ≫ Scheme.Γ.map U.hom.op

private abbrev asModule (U : (Spec A).Etale) (N : EtaleModules O (Spec A)) :=
  (ModuleCat.restrictScalars (coeff U).hom).obj (N.val.obj (op U))

private abbrev sections (O : ∀ S : Scheme.{u}, EtaleStructureSource S) (A : CommRingCat.{u}) :=
  SheafOfModules.evaluation (etaleStructureRing O (Spec A)) (op (terminal A)) ⋙
    ModuleCat.restrictScalars.{u} (coeff (terminal A)).hom

private abbrev unit {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules) (x : Γ(N, ⊤)) :
    Γ((Scheme.Modules.pullback f).obj N, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤ x

private abbrev element (U : (Spec A).Etale) (x : M) :=
  unit U.hom ((tilde.functor A).obj M) ((tilde.isoTop M).hom x)

private abbrev gen (U : (Spec A).Etale) (x : M) : (J.functor.obj M).val.obj (op U) :=
  (J.testIso U).inv.app M (element M U x)

/-- Apply `unit_conjugateEquiv` at the top open to compose two pullback units. -/
private theorem unit_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (N : Z.Modules) (x : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app N).app ⊤
      (unit f ((Scheme.Modules.pullback g).obj N) (unit g N x)) = unit (f ≫ g) N x := by
  have w := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv N
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at w
  have h := congrArg (fun a => a.app ⊤ x) w
  have h' : unit f ((Scheme.Modules.pullback g).obj N) (unit g N x) =
      ((Scheme.Modules.pullbackComp f g).inv.app N).app ⊤ (unit (f ≫ g) N x) := h
  rw [h']
  exact congrArg (fun a : (Scheme.Modules.pullback (f ≫ g)).obj N ⟶
      (Scheme.Modules.pullback (f ≫ g)).obj N => a.app ⊤ (unit (f ≫ g) N x))
    ((Scheme.Modules.pullbackComp f g).inv_hom_id_app N)

private theorem unit_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (N : Y.Modules) (x : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤ (unit f N x) = unit g N x := by
  subst g
  rfl

private theorem restrict_gen {U V : (Spec A).Etale} (i : U ⟶ V) (x : M) :
    (J.functor.obj M).val.map i.op (gen J M V x) = gen J M U x := by
  let t := (J.testIso U).app M
  let v := (J.testIso V).app M
  apply (ModuleCat.mono_iff_injective t.hom).mp inferInstance
  have a : t.hom (gen J M U x) = element M U x := congr($(t.inv_hom_id) (element M U x))
  have b : v.hom (gen J M V x) = element M V x := congr($(v.inv_hom_id) (element M V x))
  have h : t.hom ((J.functor.obj M).val.map i.op (gen J M V x)) =
      zarEtaleRestriction A M i (v.hom (gen J M V x)) :=
    congr($(J.testRestriction M i) (gen J M V x))
  rw [a, h, b]
  let N := (tilde.functor A).obj M
  let m := (tilde.isoTop M).hom x
  exact (congrArg (((Scheme.Modules.pullbackCongr (MorphismProperty.Over.w i)).hom.app N).app ⊤)
    (unit_comp i.left V.hom N m)).trans (unit_congr (MorphismProperty.Over.w i) N m)

private theorem map_gen {M M' : ModuleCat.{u} A} (a : M ⟶ M') (U : (Spec A).Etale) (x : M) :
    (J.functor.map a).val.app (op U) (gen J M U x) = gen J M' U (a x) := by
  have h := ((J.testIso U).inv.naturality a).symm
  have w := (Scheme.Modules.pullbackPushforwardAdjunction U.hom).unit.naturality
    ((tilde.functor A).map a)
  have t : (((tilde.functor A).map a).app ⊤) ((tilde.isoTop M).hom x) =
      (tilde.isoTop M').hom (a x) := congr($(tilde.toOpen_map_app a ⊤) x)
  have we : (zarAtEtaleTest A U).map a (element M U x) = element M' U (a x) := by
    have ww := congrArg (fun b => b.app ⊤ ((tilde.isoTop M).hom x)) w.symm
    exact ww.trans (congrArg (unit U.hom ((tilde.functor A).obj M')) t)
  exact (congr($h (element M U x))).trans (congrArg ((J.testIso U).inv.app M') we)

private abbrev test (f : A ⟶ B) (hf : Etale (Spec.map f)) : (Spec A).Etale :=
  Scheme.Etale.mk (Spec.map f)

private abbrev fromRing (B : CommRingCat.{u}) := (Scheme.ΓSpecIso B).inv ≫
  (Spec B).presheaf.map (⊤ : (Spec B).Opens).leTop.op

/-- `CommRingCat.hom_ext` identifies the top restriction with the affine scalar map. -/
private theorem fromRing_eq (B : CommRingCat.{u}) : fromRing B = (Scheme.ΓSpecIso B).inv :=
  CommRingCat.hom_ext rfl

private def chartIso (f : A ⟶ B) (hf : Etale (Spec.map f)) :
    (ModuleCat.restrictScalars (fromRing B).hom).obj
        ((J.functor.obj M).val.obj (op (test f hf))) ≅
      (ModuleCat.extendScalars f.hom).obj M :=
  (ModuleCat.restrictScalars (fromRing B).hom).mapIso ((J.testIso (test f hf)).app M) ≪≫
    moduleSpecΓFunctor.mapIso ((pullbackTildeIso f).app M) ≪≫
    (tilde.isoTop ((ModuleCat.extendScalars f.hom).obj M)).symm

/-- `AffineCoefficientModules.pullbackTildeIso_unit` computes the image of each generator
after the test comparison and the identification of affine global sections. -/
private theorem chartIso_gen (f : A ⟶ B) (hf : Etale (Spec.map f)) (x : M) :
    (chartIso J M f hf).hom (gen J M (test f hf) x) =
      (ModuleCat.extendRestrictScalarsAdj f.hom).unit.app M x := by
  let i := (J.testIso (test f hf)).app M
  have w : i.hom (gen J M (test f hf) x) = element M (test f hf) x :=
    congr($(i.inv_hom_id) (element M (test f hf) x))
  let t := tilde.isoTop ((ModuleCat.extendScalars f.hom).obj M)
  change t.inv (((pullbackTildeIso f).hom.app M).app ⊤ (i.hom (gen J M (test f hf) x))) = _
  rw [w]
  have h : ((pullbackTildeIso f).hom.app M).app ⊤ (element M (test f hf) x) =
      t.hom ((ModuleCat.extendRestrictScalarsAdj f.hom).unit.app M x) :=
    congr($(pullbackTildeIso_unit f M) x)
  rw [h]
  exact congr($(t.hom_inv_id) _)

private def η (U : (Spec A).Etale) : M ⟶ asModule U (J.functor.obj M) := by
  let u := ((Scheme.Modules.pullbackPushforwardAdjunction U.hom).unit.app
    ((tilde.functor A).obj M)).val.app (op ⊤)
  let h := show (coeff U).hom = (Scheme.Γ.map U.hom.op).hom.comp (fromRing A).hom by
    rw [fromRing_eq]; rfl
  exact (tilde.isoTop M).hom ≫ (ModuleCat.restrictScalars (fromRing A).hom).map u ≫
    (ModuleCat.restrictScalarsComp' _ _ _ h).inv.app _ ≫
    (ModuleCat.restrictScalars (coeff U).hom).map ((J.testIso U).inv.app M)

/-- `Scheme.ΓSpecIso_inv_naturality` identifies the scalar map on an affine test. -/
private theorem coeff_test (f : A ⟶ B) (hf : Etale (Spec.map f)) :
    (coeff (test f hf)).hom = (fromRing B).hom.comp f.hom := by
  rw [fromRing_eq]
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality f).symm

private abbrev chartRing (U : (Spec A).Etale) := (etaleStructurePresheaf (Spec A)).obj (op U)

private def evalGen (U : (Spec A).Etale) (N : ModuleCat.{u} (chartRing U))
    (g : (J.functor.obj M).val.obj (op U) ⟶ N) :
    M ⟶ (ModuleCat.restrictScalars (coeff U).hom).obj N :=
  η J M U ≫ (ModuleCat.restrictScalars (coeff U).hom).map g

private theorem bijective_test (f : A ⟶ B) (hf : Etale (Spec.map f))
    (N : ModuleCat.{u} (chartRing (test f hf))) :
    Function.Bijective (evalGen J M (test f hf) N) := by
  let U := test f hf
  let I := ModuleCat.restrictScalars.{u} (fromRing B).hom
  have i : IsIso (fromRing B) := by rw [fromRing_eq]; infer_instance
  have : I.IsEquivalence := scalar_equiv _ i
  let j := (ModuleCat.restrictScalarsComp' _ _ _ (coeff_test f hf)).app N
  let c := chartIso J M f hf
  let e := ((Functor.FullyFaithful.ofFullyFaithful I).homEquiv
    (X := (J.functor.obj M).val.obj (op U)) (Y := N)).trans
    ((c.homCongr (Iso.refl (I.obj N))).trans
      (((ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv M (I.obj N)).trans
        ((Iso.refl M).homCongr j.symm)))
  suffices evalGen J M U N = e by rw [this]; exact e.bijective
  funext g
  ext x
  change g (gen J M U x) = I.map g (c.inv ((ModuleCat.extendRestrictScalarsAdj f.hom).unit.app M x))
  rw [← chartIso_gen J M f hf x]
  exact (congrArg (I.map g).hom (congr($(c.hom_inv_id) (gen J M U x)))).symm

private abbrev charts (A : CommRingCat.{u}) := Scheme.AffineEtale.Spec (Spec A)

private theorem bijective (V : (Spec A).AffineEtale)
    (N : ModuleCat.{u} (chartRing ((charts A).obj V))) :
    Function.Bijective (evalGen J M ((charts A).obj V) N) := by
  have aux (B : CommRingCat.{u}) (g : Spec B ⟶ Spec A) (hg : Etale g) :
      let W : (Spec A).Etale := MorphismProperty.Over.mk ⊤ g hg
      ∀ N : ModuleCat.{u} (chartRing W), Function.Bijective (evalGen J M W N) := by
    obtain ⟨f, rfl⟩ := Spec.map_surjective g
    exact bijective_test J M f hg
  exact aux V.left.unop V.hom V.prop N

private def appRestrict (N : EtaleModules O (Spec A)) {U V : (Spec A).Etale} (i : U ⟶ V) :
    asModule V N ⟶ asModule U N :=
  (ModuleCat.restrictScalars (coeff V).hom).map (N.val.map i.op) ≫
    (ModuleCat.restrictScalarsComp' _ _ (coeff U).hom (by
      have h : coeff U = coeff V ≫ Scheme.Γ.map i.left.op := by
        unfold coeff
        rw [Category.assoc, ← Scheme.Γ.map_comp, ← op_comp, MorphismProperty.Over.w i]
      exact congrArg CommRingCat.Hom.hom h)).inv.app _

variable {M} {N : EtaleModules O (Spec A)} (a : M ⟶ (sections O A).obj N)

private def onChart (U : (Spec A).AffineEtale) :
    (J.functor.obj M).val.obj (op ((charts A).obj U)) ⟶ N.val.obj (op ((charts A).obj U)) :=
  (Equiv.ofBijective _ (bijective J M U _)).symm (a ≫ appRestrict N (toTerminal _))

private theorem onChart_gen (U : (Spec A).AffineEtale) (x : M) :
    onChart J a U (gen J M ((charts A).obj U) x) = N.val.map (toTerminal ((charts A).obj U)).op
      (a x) := by
  let e := Equiv.ofBijective _ (bijective J M U (N.val.obj (op ((charts A).obj U))))
  exact congr($(e.apply_symm_apply (a ≫ appRestrict N (toTerminal _))) x)

private theorem gen_ext (U : (Spec A).AffineEtale)
    {W : ModuleCat.{u} (chartRing ((charts A).obj U))}
    (g g' : (J.functor.obj M).val.obj (op ((charts A).obj U)) ⟶ W)
    (h : ∀ x : M, g (gen J M ((charts A).obj U) x) = g' (gen J M ((charts A).obj U) x)) :
    g = g' := by
  apply (bijective J M U W).injective
  ext x
  exact h x

private theorem toTerminal_comp {U V : (Spec A).Etale} (i : U ⟶ V) :
    i ≫ toTerminal V = toTerminal U :=
  MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w i)

private theorem onChart_naturality {U V : (Spec A).AffineEtale} (i : U ⟶ V) :
    let j := (charts A).map i
    (J.functor.obj M).val.map j.op ≫
      (ModuleCat.restrictScalars ((etaleStructureRing O (Spec A)).obj.map j.op).hom).map
        (onChart J a U) = onChart J a V ≫ N.val.map j.op := by
  intro j
  apply gen_ext J V
  intro x
  change onChart J a U ((J.functor.obj M).val.map j.op (gen J M ((charts A).obj V) x)) =
    N.val.map j.op (onChart J a V (gen J M ((charts A).obj V) x))
  rw [restrict_gen, onChart_gen, onChart_gen, ← N.val.map_comp_apply, ← op_comp,
    toTerminal_comp]

private def onAffines : (charts A).op ⋙ (J.functor.obj M).val.presheaf ⟶
    (charts A).op ⋙ N.val.presheaf where
  app U := (forget₂ _ AddCommGrpCat).map (onChart J a U.unop)
  naturality _ _ i := by ext x; exact congr($(onChart_naturality J a i.unop) x)

private abbrev underlying (N : EtaleModules O (Spec A)) :=
  (SheafOfModules.toSheaf.{u} (etaleStructureRing O (Spec A))).obj N

private def glue : (J.functor.obj M).val.presheaf ⟶ N.val.presheaf :=
  Functor.IsCoverDense.sheafHom (G := charts A) (ℱ' := underlying N) (onAffines J a)

private theorem glue_onChart (U : (Spec A).AffineEtale)
    (x : (J.functor.obj M).val.obj (op ((charts A).obj U))) :
    (glue J a).app (op ((charts A).obj U)) x = onChart J a U x := by
  have w := Functor.IsCoverDense.sheafHom_restrict_eq (G := charts A) (ℱ' := underlying N)
    (onAffines J a)
  exact congr($(congr_app w (op U)) x)

/-- `Functor.IsCoverDense.ext` for the underlying sheaf of sets on the affine subsite. -/
private theorem ext_affines (U : (Spec A).Etale) {x y : N.val.obj (op U)}
    (h : ∀ (Z : (Spec A).AffineEtale) (i : (charts A).obj Z ⟶ U), N.val.map i.op x =
      N.val.map i.op y) : x = y := by
  let F : Sheaf (Spec A).smallEtaleTopology (Type u) :=
    (sheafCompose (Spec A).smallEtaleTopology (forget AddCommGrpCat.{u})).obj (underlying N)
  exact Functor.IsCoverDense.ext (charts A) F U (s := x) (t := y) (fun Z i => h Z i)

private def desc : J.functor.obj M ⟶ N where
  val := PresheafOfModules.homMk (glue J a) (by
    intro U r m
    apply ext_affines (N := N) U.unop
    intro Z i
    rw [N.val.map_smul]
    have h (x : (J.functor.obj M).val.obj U) :
        N.val.map i.op ((glue J a).app U x) = onChart J a Z ((J.functor.obj M).val.map i.op x) :=
      ((glue J a).naturality_apply i.op x).symm.trans (glue_onChart J a Z _)
    rw [h, h, (J.functor.obj M).val.map_smul]
    exact (onChart J a Z).hom.map_smul _ _)

private def fromHom (g : J.functor.obj M ⟶ N) : M ⟶ (sections O A).obj N :=
  η J M (terminal A) ≫ (sections O A).map g

private theorem fromHom_desc : fromHom J (desc J a) = a := by
  let V := Scheme.AffineEtale.mk (𝟙 (Spec A))
  ext x
  have w := (glue_onChart J a V (gen J M (terminal A) x)).trans (onChart_gen J a V x)
  have t : toTerminal ((charts A).obj V) = 𝟙 (terminal A) := rfl
  have e : N.val.presheaf.map (toTerminal ((charts A).obj V)).op = 𝟙 _ := by
    erw [t, op_id, CategoryTheory.Functor.map_id]
  exact w.trans (congr($e (a x)))

private theorem desc_fromHom (g : J.functor.obj M ⟶ N) : desc J (fromHom J g) = g := by
  have r (V : (Spec A).AffineEtale) :
      (desc J (fromHom J g)).val.app (op ((charts A).obj V)) =
        g.val.app (op ((charts A).obj V)) := by
    apply gen_ext J V
    intro x
    refine (glue_onChart J _ V _).trans ((onChart_gen J _ V x).trans ?_)
    have h := PresheafOfModules.naturality_apply g.val (toTerminal ((charts A).obj V)).op
      (gen J M (terminal A) x)
    rw [restrict_gen] at h
    exact h.symm
  ext U m
  apply ext_affines (N := N) U.unop
  intro V i
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply, r]

private def homEquiv (M : ModuleCat.{u} A) (N : EtaleModules O (Spec A)) :
    (J.functor.obj M ⟶ N) ≃ (M ⟶ (sections O A).obj N) where
  toFun := fromHom J
  invFun := desc J
  left_inv := desc_fromHom J
  right_inv := fromHom_desc J

private def adj : J.functor ⊣ sections O A := by
  refine Adjunction.mkOfHomEquiv ⟨homEquiv J, ?_, ?_⟩
  · intro X Y N f g
    apply (homEquiv J X N).injective
    rw [Equiv.apply_symm_apply]
    have w (k : J.functor.obj Y ⟶ N) : homEquiv J X N (J.functor.map f ≫ k) =
        f ≫ homEquiv J Y N k := by
      ext x
      exact congrArg (k.val.app (op (terminal A))).hom (map_gen J f (terminal A) x)
    rw [w, Equiv.apply_symm_apply]
  · intro X Y Z f g
    ext
    rfl

/-- The prescribed affine module functor takes a bounded-above cochain complex of projectives
to one with K-projective stalks by `CochainComplex.isKProjective_of_projective`. -/
public theorem affine_good (F : CochainComplex (ModuleCat.{u} A) ℤ)
    (hb : ∃ n : ℤ, ∀ i, n < i → IsZero (F.X i)) (hp : ∀ i, Projective (F.X i)) :
    (schemeTests O (Spec A)).Good (associatedEtaleComplex J F) := by
  intro s
  change Geometric (Spec A) at s
  let G := Germ.sky s.point (schemeRing (Spec A)) (O (Spec A)).isSheaf ⋙ sections O A
  have hG : G.PreservesEpimorphisms := by
    constructor
    intro X Y f hf
    apply (ModuleCat.epi_iff_surjective _).mpr
    obtain ⟨t, ht⟩ := ((ModuleCat.epi_iff_surjective f).mp hf).hasRightInverse
    intro y
    exact ⟨fun x => t (y x), funext fun x => ht (y x)⟩
  let T := J.functor ⋙ s.fiber O
  have hT : T ⊣ G := (adj J).comp (Germ.adj s.point (schemeRing (Spec A)) (O (Spec A)).isSheaf)
  have hz : T.PreservesZeroMorphisms := by
    have h : (s.fiber O).Additive := (schemeTests O (Spec A)).additive s
    infer_instance
  let K : CochainComplex (ModuleCat.{u} (Germ.stalk s.point (schemeRing (Spec A)))) ℤ :=
    (T.mapHomologicalComplex (.up ℤ)).obj F
  obtain ⟨n, hn⟩ := hb
  have : K.IsStrictlyLE n := (K.isStrictlyLE_iff n).mpr fun i hi => T.map_isZero (hn i hi)
  have hp' (i) : Projective (K.X i) := hT.map_projective _ (hp i)
  exact CochainComplex.isKProjective_of_projective K n

open EtaleComplexesPullbackCoherence

private abbrev topTest (f : A ⟶ B) := (etaleBaseChange (Spec.map f)).obj (terminal A)

private theorem topTest_iso (f : A ⟶ B) : IsIso (toTerminal (topTest f)) := by
  have : IsIso (topTest f).hom :=
    (IsPullback.of_hasPullback (terminal A).hom (Spec.map f)).isIso_snd_of_isIso
      (inferInstanceAs (IsIso (𝟙 (Spec A))))
  let e : topTest f ≅ terminal B := MorphismProperty.Over.isoMk (asIso (topTest f).hom)
    (Category.comp_id _)
  exact e.isIso_hom

private theorem coeff_square (f : A ⟶ B) :
    ((etaleStructureRing O (Spec B)).obj.map (toTerminal (topTest f)).op).hom.comp
      ((coeff (terminal B)).hom.comp f.hom) =
    ((L.ringed (Spec.map f)).ringMap.hom.app (op (terminal A))).hom.comp
      (coeff (terminal A)).hom := by
  have coeff_id (C : CommRingCat.{u}) : coeff (terminal C) = (Scheme.ΓSpecIso C).inv :=
    CommRingCat.hom_ext rfl
  rw [(L.ringed (Spec.map f)).ringMap_eq, coeff_id, coeff_id]
  have e : f ≫ (Scheme.ΓSpecIso B).inv = (Scheme.ΓSpecIso A).inv ≫ Scheme.Γ.map (Spec.map f).op :=
    Scheme.ΓSpecIso_inv_naturality f
  have ht : (topTest f).hom ≫ Spec.map f = pullback.fst (terminal A).hom (Spec.map f) := by
    exact pullback.condition.symm.trans (Category.comp_id _)
  have h : (f ≫ (Scheme.ΓSpecIso B).inv) ≫ Scheme.Γ.map (topTest f).hom.op =
      (Scheme.ΓSpecIso A).inv ≫ Scheme.Γ.map (pullback.fst (terminal A).hom (Spec.map f)).op := by
    rw [e, Category.assoc, ← Scheme.Γ.map_comp, ← op_comp, ht]
  exact congrArg CommRingCat.Hom.hom h

private def sectionsPush (f : A ⟶ B) :
    sections O B ⋙ ModuleCat.restrictScalars f.hom ≅
      etaleModulePushforward (L.ringed (Spec.map f)) ⋙ sections O A := by
  let F := sections O B ⋙ ModuleCat.restrictScalars f.hom
  let G := etaleModulePushforward (L.ringed (Spec.map f)) ⋙ sections O A
  let V := topTest f
  let i := toTerminal V
  let b : F ⟶ G := {
    app N := ModuleCat.ofHom (R := ↥A) (X := ↥(F.obj N)) (Y := ↥(G.obj N)) {
      toFun := fun m => N.val.map i.op m
      map_add' := fun _ _ => map_add (N.val.map i.op).hom _ _
      map_smul' := fun r m => by
        let y : N.val.obj (op (terminal B)) := m
        let t : (etaleStructureRing O (Spec B)).obj.obj (op (terminal B)) :=
          (coeff (terminal B)).hom (f.hom r)
        change N.val.map i.op (t • y) = _
        rw [N.val.map_smul]
        exact congrArg (fun u : (etaleStructureRing O (Spec B)).obj.obj (op V) =>
          u • (show N.val.obj (op V) from N.val.map i.op y))
          (DFunLike.congr_fun (coeff_square L f) r) }
    naturality := fun _ _ g => by
      ext x
      exact (PresheafOfModules.naturality_apply g.val i.op x).symm }
  have hb (N) : IsIso (b.app N) := by
    have := topTest_iso f
    rw [← isIso_iff_of_reflects_iso _ (forget₂ (ModuleCat.{u} A) AddCommGrpCat)]
    exact N.val.presheaf.map_isIso (toTerminal (topTest f)).op
  have := NatIso.isIso_of_isIso_app b
  exact asIso b

end Affine

omit [SourceTheory.{u}] in
/-- For a ring map and the given affine module functors, étale module pullback along its
spectrum is naturally isomorphic on associated modules to extension of scalars followed
by the target affine module functor. -/
public theorem raw_affine {B C : CommRingCat.{u}} (J : AffineEtaleModuleSource O B)
    (J' : AffineEtaleModuleSource O C) (f : B ⟶ C) :
    Nonempty (J.functor ⋙ etaleModulePullback (L.ringed (Spec.map f)) ≅
      ModuleCat.extendScalars f.hom ⋙ J'.functor) := by
  let a := (Affine.adj J).comp
    (EtaleComplexesPullbackCoherence.etalePullPushAdjunction (L.ringed (Spec.map f)))
  let b := (ModuleCat.extendRestrictScalarsAdj f.hom).comp (Affine.adj J')
  exact ⟨Adjunction.leftAdjointUniq a (b.ofNatIsoRight (Affine.sectionsPush L f))⟩

end MathlibExt.AlgebraicGeometry.SpaceFamily
