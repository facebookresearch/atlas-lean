/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
public import Mathlib.CategoryTheory.Center.Linear

/-!
# The action of global functions on small étale modules

The ring of global functions of a scheme acts on the category of its small étale modules by natural
endomorphisms, and inverse images of modules are compatible with these actions.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence

universe u

set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SmallEtaleModuleScalars

variable (O : ∀ X : Scheme.{u}, EtaleStructureSource X) {X Y : Scheme.{u}}

-- The restriction of global functions of a scheme to a small étale test scheme.
@[expose] def restrictFunction (X : Scheme.{u}) (U : X.Etaleᵒᵖ) :
    Γ(X, ⊤) →+* (etaleStructureRing O X).obj.obj U :=
  U.unop.hom.appTop.hom

private theorem restrictFunction_map {U V : X.Etaleᵒᵖ} (a : U ⟶ V) (r : Γ(X, ⊤)) :
    ((etaleStructureRing O X).obj.map a).hom (restrictFunction O X U r) =
      restrictFunction O X V r := by
  have h : a.unop.left ≫ U.unop.hom = V.unop.hom := by cat_disch
  have h' : U.unop.hom.appTop ≫ a.unop.left.appTop = V.unop.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, h]
  exact congrArg (fun g => g.hom r) h'

/-- Multiplication by a global function on the sections over an étale test scheme. -/
private def scalarMap (r : Γ(X, ⊤)) (M : EtaleModules O X) (U : X.Etaleᵒᵖ) :
    M.val.obj U →ₗ[(etaleStructureRing O X).obj.obj U] M.val.obj U where
  toFun m := restrictFunction O X U r • m
  map_add' _ _ := smul_add _ _ _
  map_smul' s m := by
    have h : restrictFunction O X U r * s = s * restrictFunction O X U r :=
      mul_comm (G := Γ(U.unop.left, ⊤)) _ _
    rw [RingHom.id_apply, smul_smul, smul_smul, h]

/-- Multiplication by a global function on a small étale module. -/
private def scalarHom (r : Γ(X, ⊤)) (M : EtaleModules O X) : M ⟶ M :=
  ⟨{ app U := ModuleCat.ofHom (scalarMap O r M U)
     naturality {U V} a := by
      ext x
      exact ((M.val.map_smul a (restrictFunction O X U r) x).trans
        (congrArg (· • M.val.map a x) (restrictFunction_map O a r))).symm }⟩

-- The action of the global functions of a scheme on its small étale modules: a global function `r`
-- acts on the sections over an étale test scheme `U` as multiplication by the restriction of `r` to
-- `U`.
def scalarRingHom (X : Scheme.{u}) : Γ(X, ⊤) →+* CatCenter (EtaleModules O X) where
  toFun r := .of
    { app M := scalarHom O r M
      naturality {M N} g := by
        apply SheafOfModules.hom_ext
        ext U x
        exact ((g.val.app U).hom.map_smul _ x).symm }
  map_one' := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    ext U x
    exact (congrArg (· • x) (map_one (restrictFunction O X U))).trans (one_smul _ _)
  map_mul' r s := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    ext U x
    exact (congrArg (· • x) (map_mul (restrictFunction O X U) r s)).trans (mul_smul _ _ _)
  map_zero' := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    ext U x
    exact (congrArg (· • x) (map_zero (restrictFunction O X U))).trans (zero_smul _ _)
  map_add' r s := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    ext U x
    exact (congrArg (· • x) (map_add (restrictFunction O X U) r s)).trans (add_smul _ _ _)

theorem scalarRingHom_app_val_app_apply (r : Γ(X, ⊤)) (M : EtaleModules O X) (U : X.Etaleᵒᵖ)
    (x : M.val.obj U) :
    (((scalarRingHom O X r).app M).val.app U).hom x = restrictFunction O X U r • x := by
  rfl

variable {O}

private theorem ringMap_restrictFunction {f : X ⟶ Y} (D : EtaleRingedMapSource O f)
    (U : Y.Etaleᵒᵖ) (r : Γ(Y, ⊤)) :
    letI := D.continuous
    (D.ringMap.hom.app U).hom (restrictFunction O Y U r) =
      restrictFunction O X (op ((etaleBaseChange f).obj U.unop)) (f.appTop.hom r) := by
  have h : U.unop.hom.appTop ≫ (pullback.fst U.unop.hom f).appTop =
      f.appTop ≫ (pullback.snd U.unop.hom f).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, pullback.condition]
  exact (congrArg (fun g => g.hom (restrictFunction O Y U r)) (D.ringMap_eq U.unop)).trans
    (congrArg (fun g => g.hom r) h)

private theorem pushforward_map_scalarRingHom_app {f : X ⟶ Y} (D : EtaleRingedMapSource O f)
    (r : Γ(Y, ⊤)) (M : EtaleModules O X) :
    (etaleModulePushforward D).map ((scalarRingHom O X (f.appTop.hom r)).app M) =
      (scalarRingHom O Y r).app ((etaleModulePushforward D).obj M) := by
  apply SheafOfModules.hom_ext
  ext U x
  exact congrArg (fun s => s • (show M.val.obj (op ((etaleBaseChange f).obj U.unop)) from x))
    (ringMap_restrictFunction D U r).symm

-- The inverse image of small étale modules along a morphism of schemes `f` sends the action of a
-- global function of the target to the action of its pullback along `f`.
theorem pullback_map_scalarRingHom_app {f : X ⟶ Y} (D : EtaleRingedMapSource O f) (r : Γ(Y, ⊤))
    (M : EtaleModules O Y) :
    (etaleModulePullback D).map ((scalarRingHom O Y r).app M) =
      (scalarRingHom O X (f.appTop.hom r)).app ((etaleModulePullback D).obj M) := by
  apply ((etalePullPushAdjunction D).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, pushforward_map_scalarRingHom_app]
  exact ((etalePullPushAdjunction D).unit.naturality ((scalarRingHom O Y r).app M)).symm.trans
    ((scalarRingHom O Y r).naturality ((etalePullPushAdjunction D).unit.app M)).symm

end MathlibExt.AlgebraicGeometry.SmallEtaleModuleScalars
