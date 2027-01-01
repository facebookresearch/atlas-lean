/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

/-!
# Pulling a module section back to an open

The unit of the module pullback–pushforward adjunction, followed by restriction, pulls sections
back to any open above their domain. This operation respects composition and evaluates an
actual pulled-back structure-module morphism at one.
-/

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback localPullbackOn)

@[expose] public noncomputable section

namespace AlgebraicGeometry.LineSectionBaseChange

variable {X Y Z : Scheme.{0}}

/-- The native restricted pullback of sections as an additive homomorphism. -/
def pullAddHom (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    Γ(M, U) →+ Γ((Scheme.Modules.pullback f).obj M, V) :=
  let unit := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U
  let res := ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op
  (unit ≫ res).hom.copy (localPullbackOn f M U V h) rfl

/-- Restriction of the pullback is semilinear for the map on functions. -/
lemma pull_smul (f : Y ⟶ X) (M : X.Modules) {U V} (h : V ≤ f ⁻¹ᵁ U)
    (a : Γ(X, U)) (s : Γ(M, U)) :
    localPullbackOn f M U V h (a • s) = f.appLE U V h a • localPullbackOn f M U V h s := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  change ((Scheme.Modules.pullback f).obj M).presheaf.map _ (η.app U (a • s)) = _
  rw [Scheme.Modules.Hom.app_smul]
  exact ((Scheme.Modules.pullback f).obj M).map_smul _ (f.app U a) _

/-- Pulling back a restricted section agrees with restricting its pullback. -/
lemma pull_res (f : Y ⟶ X) (M : X.Modules) {U U' V V'} (a : U' ≤ U) (b : V' ≤ V)
    (h : V ≤ f ⁻¹ᵁ U) (h' : V' ≤ f ⁻¹ᵁ U') (s : Γ(M, U)) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE b).op (localPullbackOn f M U V h s) =
      localPullbackOn f M U' V' h' (M.presheaf.map (homOfLE a).op s) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  have e := ConcreteCategory.congr_hom (η.mapPresheaf.naturality (homOfLE a).op) s
  let N := (Scheme.Modules.pullback f).obj M
  change η.app U' (M.presheaf.map _ s) = N.presheaf.map _ (η.app U s) at e
  change N.presheaf.map _ (N.presheaf.map _ (η.app U s)) = N.presheaf.map _ (η.app U' _)
  rw [e]
  change (N.presheaf.map (homOfLE h).op ≫ N.presheaf.map (homOfLE b).op) _ =
    (N.presheaf.map ((Opens.map f.base).map (homOfLE a)).op ≫ N.presheaf.map (homOfLE h').op) _
  rw [← N.presheaf.map_comp, ← N.presheaf.map_comp]
  rfl

private lemma topHom_iso {M : X.Modules} (U : X.Opens) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app M).app U ≫
      ((Scheme.Modules.pullback U.ι).obj M).presheaf.map
        (homOfLE (show ⊤ ≤ U.ι ⁻¹ᵁ U by simp)).op) := by
  have η := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction U.ι)
    (Scheme.Modules.pullbackPushforwardAdjunction U.ι) M
  let e := (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M
  have edit : ((Scheme.Modules.restrictAdjunction U.ι).unit.app M).app U ≫
      e.app (U.ι ⁻¹ᵁ U) = ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app M).app U :=
    congrArg (fun k ↦ Scheme.Modules.Hom.app k U) η
  rw [← edit, Scheme.Modules.restrictAdjunction_unit_app_app]
  have hi : U.ι ''ᵁ U.ι ⁻¹ᵁ U = U := by simp
  have hj : U.ι ⁻¹ᵁ U = ⊤ := by simp
  change IsIso ((M.presheaf.map (eqToHom hi).op ≫ e.app (U.ι ⁻¹ᵁ U)) ≫
    ((Scheme.Modules.pullback U.ι).obj M).presheaf.map (eqToHom hj.symm).op)
  have _eIso : IsIso e := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M |>.isIso_hom
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullback U.ι).obj M).presheaf.map (eqToHom hj.symm).op)).comp
    ((ConcreteCategory.bijective_of_isIso (e.app (U.ι ⁻¹ᵁ U))).comp
      (ConcreteCategory.bijective_of_isIso (M.presheaf.map (eqToHom hi).op)))

/-- Pulling to the top of an open subscheme identifies its sections with sections over that open. -/
lemma bijective_open (M : X.Modules) (U : X.Opens) :
    Function.Bijective (localPullbackOn U.ι M U ⊤ (by simp)) :=
  (ConcreteCategory.isIso_iff_bijective _).mp (topHom_iso (M := M) U)

/-- Iterated pullback of a section agrees with pullback along the composite under the canonical
pullback-composition isomorphism. -/
lemma pull_comp (f : Y ⟶ X) (g : Z ⟶ Y) (M : X.Modules) {U V W}
    (a : V ≤ f ⁻¹ᵁ U) (b : W ≤ g ⁻¹ᵁ V) (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp g f).inv.app M).app W (localPullbackOn (g ≫ f) M U W
      (b.trans ((Opens.map g.base).map (homOfLE a)).le) s) =
      localPullbackOn g ((Scheme.Modules.pullback f).obj M) V W b
        (localPullbackOn f M U V a s) := by
  let t := (Scheme.Modules.pullbackComp g f).inv.app M
  let N := (Scheme.Modules.pullback f).obj M
  let d : W ≤ (g ≫ f) ⁻¹ᵁ U := b.trans ((Opens.map g.base).map (homOfLE a)).le
  have hn := ConcreteCategory.congr_hom (t.mapPresheaf.naturality (homOfLE d).op)
    (localPullback (g ≫ f) M U s)
  refine hn.trans ?_
  change ((Scheme.Modules.pullback g).obj N).presheaf.map _
      (t.app ((g ≫ f) ⁻¹ᵁ U) (localPullback (g ≫ f) M U s)) = _
  rw [show t.app _ (localPullback (g ≫ f) M U s) = _ from
    Scheme.Modules.PullSections.pullbackComp_inv_app_localPullback g f M U s]
  have hr := pull_res g N a (le_refl W) d b (localPullback f M U s)
  have resId (x : Γ((Scheme.Modules.pullback g).obj N, W)) :
      ((Scheme.Modules.pullback g).obj N).presheaf.map (homOfLE (le_refl W)).op x = x := by
    change ((Scheme.Modules.pullback g).obj N).presheaf.map (𝟙 (op W)) x = x
    rw [((Scheme.Modules.pullback g).obj N).presheaf.map_id]
    rfl
  exact (resId _).symm.trans hr

/-- Pulling back the value at one agrees with evaluating the pulled-back morphism at one. -/
lemma pull_section (f : Y ⟶ X) {M : X.Modules} (s : Section M) (U : X.Opens) (V : Y.Opens)
    (h : V ≤ f ⁻¹ᵁ U) :
    localPullbackOn f M U V h (s.app U (1 : Γ(X, U))) =
      (pullbackSection f s).app V (1 : Γ(Y, V)) := by
  let _ra : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  let ε : (Scheme.Modules.pullback f).obj (structureModule X) ⟶ structureModule Y :=
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  let unit : structureModule X ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let η := Scheme.Modules.pullbackPushforwardAdjunction f
  have hε : η.unit.app (structureModule X) ≫ (Scheme.Modules.pushforward f).map ε = unit :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have cancel : ε ≫ pullbackSection f s = (Scheme.Modules.pullback f).map s :=
    IsIso.hom_inv_id_assoc (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)
      ((SheafOfModules.pullback f.toRingCatSheafHom).map s)
  have eqn : s ≫ η.unit.app M = unit ≫
      (Scheme.Modules.pushforward f).map (pullbackSection f s) := by
    rw [← hε, Category.assoc, ← Functor.map_comp, cancel]
    exact η.unit.naturality s
  have he := congrArg (fun t : structureModule X ⟶ (Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj M) ↦ t.app U (1 : Γ(X, U))) eqn
  have h₁ : localPullback f M U (s.app U (1 : Γ(X, U))) =
      (pullbackSection f s).app (f ⁻¹ᵁ U) (f.app U (1 : Γ(X, U))) := he
  rw [map_one] at h₁
  change ((Scheme.Modules.pullback f).obj M).presheaf.map _ (localPullback f M U _) = _
  rw [h₁]
  exact (PresheafOfModules.naturality_apply (pullbackSection f s).val (homOfLE h).op
    (1 : Γ(Y, f ⁻¹ᵁ U))).symm.trans (congrArg _ (PresheafOfModules.unit_map_one _ _))

end AlgebraicGeometry.LineSectionBaseChange
