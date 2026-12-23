/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleModuleScalars
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Functor.Flat

/-!
# The small étale module associated to the coordinate ring of an affine scheme

The small étale module associated to the coordinate ring `A` of an affine scheme is the structure
sheaf, and multiplication by an element of `A` corresponds to multiplication by the corresponding
global function.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SmallEtaleModuleScalars

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AffineEtaleModuleUnit

/-- The structure sheaf of a scheme, as a module over itself. -/
private abbrev structureModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

section scheme

variable {X Y Z : Scheme.{u}}

/-- The map of structure sheaves of a morphism of schemes, as a map to a direct image. -/
private def toPushforward (f : X ⟶ Y) :
    structureModule Y ⟶ (Scheme.Modules.pushforward f).obj (structureModule X) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

/-- The canonical map from the inverse image of the structure sheaf to the structure sheaf. -/
private def fromPullback (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (structureModule Y) ⟶ structureModule X :=
  SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom

private instance isIso_fromPullback (f : X ⟶ Y) : IsIso (fromPullback f) := by
  have : (TopologicalSpace.Opens.map f.base).Final := final_of_representablyFlat _
  have h : IsIso (C := SheafOfModules.{u} X.ringCatSheaf)
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := inferInstance
  exact h

/-- The inverse image of the structure sheaf is the structure sheaf. -/
private def fromPullbackIso (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (structureModule Y) ≅ structureModule X :=
  asIso (fromPullback f)

private theorem unit_fromPullback (f : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (structureModule Y) ≫
      (Scheme.Modules.pushforward f).map (fromPullback f) = toPushforward f :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

private theorem toPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    toPushforward g ≫ (Scheme.Modules.pushforward g).map (toPushforward f) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (structureModule X) =
        toPushforward (f ≫ g) := by
  apply Scheme.Modules.hom_ext
  intro U
  rfl

private theorem fromPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).hom.app (structureModule Z) ≫ fromPullback (f ≫ g) =
      (Scheme.Modules.pullback f).map (fromPullback g) ≫ fromPullback f := by
  rw [← Iso.app_hom, ← Iso.eq_inv_comp]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, unit_fromPullback, Functor.map_comp]
  have h := unit_conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f))
      (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
        (Scheme.Modules.pullbackComp f g).inv (structureModule Z)
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  rw [Iso.app_inv, ← reassoc_of% h]
  have h₁ := (Scheme.Modules.pushforwardComp f g).hom.naturality
    ((Scheme.Modules.pullback f).map (fromPullback g) ≫ fromPullback f)
  rw [← h₁, ← toPushforward_comp, ← unit_fromPullback g, ← unit_fromPullback f]
  have h₂ := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality (fromPullback g)
  have h₃ := congrArg (Scheme.Modules.pushforward g).map h₂
  simp only [Functor.map_comp, Functor.id_map, Functor.comp_map] at h₃
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₃]

private theorem fromPullback_congr {f g : X ⟶ Y} (h : f = g) :
    (Scheme.Modules.pullbackCongr h).hom.app (structureModule Y) ≫ fromPullback g =
      fromPullback f := by
  subst h
  simp [Scheme.Modules.pullbackCongr]

/-- The restriction of a global function to an open subset. -/
private def restrictOpen (X : Scheme.{u}) (W : X.Opensᵒᵖ) : Γ(X, ⊤) →+* X.ringCatSheaf.obj.obj W :=
  (X.presheaf.map (homOfLE (le_top : W.unop ≤ ⊤)).op).hom

private theorem restrictOpen_map {V W : X.Opensᵒᵖ} (a : V ⟶ W) (r : Γ(X, ⊤)) :
    (X.ringCatSheaf.obj.map a).hom (restrictOpen X V r) = restrictOpen X W r :=
  congrArg (fun g => g.hom r) (X.presheaf.map_comp (homOfLE (le_top : V.unop ≤ ⊤)).op a).symm

/-- Multiplication by a global function on the structure sheaf. -/
private def mulHom (r : Γ(X, ⊤)) : structureModule X ⟶ structureModule X where
  val :=
    { app W := ModuleCat.ofHom (X := X.ringCatSheaf.obj.obj W) (Y := X.ringCatSheaf.obj.obj W)
        { toFun s := s * restrictOpen X W r
          map_add' _ _ := add_mul _ _ _
          map_smul' _ _ := mul_assoc _ _ _ }
      naturality {V W} a := by
        refine ModuleCat.hom_ext (LinearMap.ext fun s : X.ringCatSheaf.obj.obj V => ?_)
        exact ((map_mul (X.ringCatSheaf.obj.map a).hom s (restrictOpen X V r)).trans
          (congrArg ((X.ringCatSheaf.obj.map a).hom s * ·) (restrictOpen_map a r))).symm }

private theorem mulHom_toPushforward (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    mulHom r ≫ toPushforward f =
      toPushforward f ≫ (Scheme.Modules.pushforward f).map (mulHom (f.appTop.hom r)) := by
  apply Scheme.Modules.hom_ext
  intro W
  ext s
  have h : (f.app W).hom (restrictOpen Y (op W) r) =
      restrictOpen X (op (f ⁻¹ᵁ W)) (f.appTop.hom r) :=
    congrArg (fun g => g.hom r) (f.naturality (homOfLE (le_top : W ≤ ⊤)).op)
  exact (map_mul (f.app W).hom (show Γ(Y, W) from s) (restrictOpen Y (op W) r)).trans
    (congrArg ((f.app W).hom (show Γ(Y, W) from s) * ·) h)

/-- The inverse image is compatible with multiplication by global functions. -/
private theorem pullback_map_mulHom (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (mulHom r) ≫ fromPullback f =
      fromPullback f ≫ mulHom (f.appTop.hom r) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  have h := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality (mulHom r)
  dsimp only [Functor.id_map, Functor.comp_map, Functor.id_obj] at h
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
    reassoc_of% unit_fromPullback f, ← mulHom_toPushforward, ← reassoc_of% h, unit_fromPullback]

private theorem unit_comparison_fromPullback (b : X ⟶ Y) (p : Y ⟶ Z) (q : X ⟶ Z) (h : b ≫ p = q) :
    (Scheme.Modules.pullbackPushforwardAdjunction b).unit.app
        ((Scheme.Modules.pullback p).obj (structureModule Z)) ≫
      (Scheme.Modules.pushforward b).map ((Scheme.Modules.pullbackComp b p ≪≫
        Scheme.Modules.pullbackCongr h).hom.app (structureModule Z) ≫ fromPullback q) =
          fromPullback p ≫ toPushforward b := by
  have h₁ := (Scheme.Modules.pullbackPushforwardAdjunction b).unit.naturality (fromPullback p)
  dsimp only [Functor.id_map, Functor.comp_map, Functor.id_obj] at h₁
  rw [Iso.trans_hom, NatTrans.comp_app, Category.assoc, fromPullback_congr, fromPullback_comp,
    Functor.map_comp, ← unit_fromPullback b, ← reassoc_of% h₁]

end scheme

section tilde

variable (A : CommRingCat.{u}) {X : Scheme.{u}}

/-- The sheaf associated to multiplication by a ring element is multiplication by the corresponding
function. -/
private theorem tilde_map_smul_id (a : A) :
    (tilde.functor A).map (a • 𝟙 (ModuleCat.of A A)) = mulHom ((Scheme.ΓSpecIso A).inv.hom a) := by
  apply (SheafOfModules.unitHomEquiv (R := (Spec A).ringCatSheaf)
    (structureModule (Spec A))).injective
  apply Subtype.ext
  funext W
  have h := congrArg (fun q => q.hom (1 : A))
    (tilde.toOpen_map_app (a • 𝟙 (ModuleCat.of A A)) W.unop)
  have h₀ (x : A) : (tilde.toOpen (ModuleCat.of A A) W.unop).hom x =
      restrictOpen (Spec A) W ((Scheme.ΓSpecIso A).inv.hom x) := rfl
  have h₁ : (tilde.toOpen (ModuleCat.of A A) W.unop).hom (1 : A) =
      (1 : (Spec A).presheaf.obj W) :=
    (h₀ 1).trans ((congrArg (restrictOpen (Spec A) W) (map_one (Scheme.ΓSpecIso A).inv.hom)).trans
      (map_one (restrictOpen (Spec A) W)))
  have h₂ : (tilde.toOpen (ModuleCat.of A A) W.unop).hom (a • (1 : A)) =
      restrictOpen (Spec A) W ((Scheme.ΓSpecIso A).inv.hom a) := by
    rw [smul_eq_mul, mul_one]
    exact h₀ a
  have h₃ : (((tilde.functor A).map (a • 𝟙 (ModuleCat.of A A))).app W.unop).hom
      ((tilde.toOpen (ModuleCat.of A A) W.unop).hom (1 : A)) =
        restrictOpen (Spec A) W ((Scheme.ΓSpecIso A).inv.hom a) := h.trans h₂
  rw [h₁] at h₃
  exact h₃.trans (one_mul (M := (Spec A).presheaf.obj W) _).symm

private theorem restrictOpen_top (r : Γ(X, ⊤)) : restrictOpen X (op ⊤) r = r :=
  congrArg (fun g => g.hom r) (X.presheaf.map_id (op ⊤))

variable {A}

/-- Under the identification of the global sections of the inverse image of the structure sheaf of
an affine scheme with global functions, the map induced by multiplication by a ring element is
multiplication by the corresponding function. -/
private theorem fromPullback_app_top_map_tilde (f : X ⟶ Spec A) (a : A)
    (y : Γ((Scheme.Modules.pullback f).obj ((tilde.functor A).obj (ModuleCat.of A A)), ⊤)) :
    (show Γ(X, ⊤) from ((fromPullback f).app ⊤).hom ((((Scheme.Modules.pullback f).map
      ((tilde.functor A).map (a • 𝟙 (ModuleCat.of A A)))).app ⊤).hom y)) =
        f.appTop.hom ((Scheme.ΓSpecIso A).inv.hom a) *
          (show Γ(X, ⊤) from ((fromPullback f).app ⊤).hom y) := by
  let r := f.appTop.hom ((Scheme.ΓSpecIso A).inv.hom a)
  have h : (Scheme.Modules.pullback f).map ((tilde.functor A).map (a • 𝟙 (ModuleCat.of A A))) ≫
      fromPullback f = fromPullback f ≫ mulHom r := by
    rw [tilde_map_smul_id]
    exact pullback_map_mulHom f _
  let z : Γ(X, ⊤) := ((fromPullback f).app ⊤).hom y
  have h₁ : z * (show Γ(X, ⊤) from restrictOpen X (op ⊤) r) = r * z :=
    (congrArg (z * ·) (restrictOpen_top r)).trans (mul_comm _ _)
  exact (congrArg (fun g => (Scheme.Modules.Hom.app g ⊤).hom y) h).trans h₁

end tilde

section affine

variable (A : CommRingCat.{u})

private theorem zarEtaleRestriction_fromPullback {U V : (Spec A).Etale} (a : U ⟶ V) :
    zarEtaleRestriction A (ModuleCat.of A A) a ≫ (fromPullback U.hom).app ⊤ =
      (fromPullback V.hom).app ⊤ ≫ (toPushforward a.left).app ⊤ :=
  congrArg (fun φ => φ.app ⊤) (unit_comparison_fromPullback a.left V.hom U.hom (by cat_disch))

variable {A} {O : ∀ X : Scheme.{u}, EtaleStructureSource X}

/-- The value of the small étale module associated to the coordinate ring at an étale test scheme is
the ring of functions of the test scheme. -/
private def unitTestIso (J : AffineEtaleModuleSource O A) (U : (Spec A).Etale) :
    (J.functor.obj (ModuleCat.of A A)).val.obj (op U) ≅
      (SheafOfModules.unit (etaleStructureRing O (Spec A))).val.obj (op U) :=
  (J.testIso U).app (ModuleCat.of A A) ≪≫
    (SheafOfModules.evaluation U.left.ringCatSheaf (op ⊤)).mapIso (fromPullbackIso U.hom)

-- The functor that associates small étale modules on `Spec A` to `A`-modules sends multiplication
-- by an element `a` of `A` on the module `A` to the action of the global function of `Spec A` that
-- corresponds to `a`.
theorem functor_map_smul_id (J : AffineEtaleModuleSource O A) (a : A) :
    J.functor.map (a • 𝟙 (ModuleCat.of A A)) =
      (scalarRingHom O (Spec A) ((Scheme.ΓSpecIso A).inv.hom a)).app
        (J.functor.obj (ModuleCat.of A A)) := by
  apply SheafOfModules.hom_ext
  ext U x
  obtain ⟨U⟩ := U
  apply (unitTestIso J U).toLinearEquiv.injective
  let y : Γ((Scheme.Modules.pullback U.hom).obj ((tilde.functor A).obj (ModuleCat.of A A)), ⊤) :=
    ((J.testIso U).hom.app (ModuleCat.of A A)).hom x
  have h₁ := congrArg (fun g => g.hom x) ((J.testIso U).hom.naturality (a • 𝟙 (ModuleCat.of A A)))
  have h₂ := (unitTestIso J U).toLinearEquiv.map_smul
    (restrictFunction O (Spec A) (op U) ((Scheme.ΓSpecIso A).inv.hom a)) x
  rw [scalarRingHom_app_val_app_apply]
  exact ((congrArg ((fromPullback U.hom).app ⊤).hom h₁).trans
    (fromPullback_app_top_map_tilde U.hom a y)).trans h₂.symm

-- The small étale module on `Spec A` associated to the `A`-module `A` is the structure sheaf of the
-- small étale site.
def unitIso (J : AffineEtaleModuleSource O A) :
    J.functor.obj (ModuleCat.of A A) ≅ SheafOfModules.unit (etaleStructureRing O (Spec A)) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso (PresheafOfModules.isoMk
    (fun U => unitTestIso J U.unop) (by
      intro U V f
      ext x
      have h₁ := congrArg (fun g => g x) (J.testRestriction (ModuleCat.of A A) f.unop)
      have h₂ := congrArg (fun g => g (((J.testIso U.unop).hom.app (ModuleCat.of A A)).hom x))
        (zarEtaleRestriction_fromPullback A f.unop)
      exact (congrArg ((fromPullback V.unop.hom).app ⊤) h₁).trans h₂))

end affine

end MathlibExt.AlgebraicGeometry.AffineEtaleModuleUnit
