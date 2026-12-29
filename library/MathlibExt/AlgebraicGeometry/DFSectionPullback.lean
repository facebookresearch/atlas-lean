/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
public import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.Modules.CechOne
import MathlibExt.AlgebraicGeometry.SphericalTwists.FlatBaseChange

/-!
# Pullbacks of sections on subopens

Compute the native pullback comparisons on sections over any subopen of a preimage.
Allowing that further restriction keeps the open fixed when changing the factorization
of a scheme morphism.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

open CoherentCurveLinearSeries LineBundleTaskContracts

universe u

variable {X Y Z : Scheme.{u}} {L M : X.Modules} {U U' : X.Opens} {V V' : Y.Opens} {W : Z.Opens}

/-- Applying a module map commutes with restriction of sections from `U` to `U' ≤ U`,
by `AlgebraicGeometry.Scheme.Modules.app_restr` in presheaf notation. -/
theorem app_res (φ : L ⟶ M) (h : U' ≤ U) (s : Γ(L, U)) :
    φ.app U' (L.presheaf.map (homOfLE h).op s) =
      M.presheaf.map (homOfLE h).op (φ.app U s) :=
  app_restr φ h s

variable (f : Y ⟶ X) (h : V ≤ f ⁻¹ᵁ U)

/-- For `V' ≤ V ≤ f ⁻¹ᵁ U`, pulling a section on `U` back to `V` and restricting to `V'`
agrees with pulling back to `V'` directly, by `FlatBaseChange.pull_res` with `U` fixed. -/
theorem res_localPullbackOn (k : V' ≤ V) (s : Γ(L, U)) :
    ((pullback f).obj L).presheaf.map (homOfLE k).op (localPullbackOn f L U V h s) =
      localPullbackOn f L U V' (k.trans h) s := by
  have e := FlatBaseChange.pull_res f h (k.trans h) le_rfl k L s
  change _ = PullbackSections.pull f (k.trans h) L (L.presheaf.map (𝟙 (op U)) s) at e
  rw [L.presheaf.map_id, ConcreteCategory.id_apply] at e
  exact e

/-- For `U ≤ U'` and `V ≤ f ⁻¹ᵁ U`, restricting a section on `U'` to `U` before pulling it back
to `V` gives the same section as pulling it back directly, by `FlatBaseChange.pull_res`
with `V` fixed. -/
theorem localPullbackOn_res (e : U ≤ U') (s : Γ(L, U')) :
    localPullbackOn f L U V h (L.presheaf.map (homOfLE e).op s) =
      localPullbackOn f L U' V (fun _ hx => e (h hx)) s := by
  have he := FlatBaseChange.pull_res f (U := U') (V := V) (fun _ hx => e (h hx)) h e le_rfl L s
  change ((pullback f).obj L).presheaf.map (𝟙 (op V)) _ = _ at he
  rw [((pullback f).obj L).presheaf.map_id, ConcreteCategory.id_apply] at he
  exact he.symm

/-- Pullback of sections from `U` to `V ≤ f ⁻¹ᵁ U` is semilinear for the map `f.appLE U V h` on
regular functions, by `PullbackSections.pull_smul`. -/
theorem localPullbackOn_smul (r : Γ(X, U)) (s : Γ(L, U)) :
    localPullbackOn f L U V h (r • s) = f.appLE U V h r • localPullbackOn f L U V h s :=
  PullbackSections.pull_smul f h L r s

/-- A module morphism applied on `U` before pulling back to `V ≤ f ⁻¹ᵁ U` gives the same section
as its pullback applied on `V` afterwards, by `FlatBaseChange.pull_naturality`. -/
theorem map_localPullbackOn (φ : L ⟶ M) (s : Γ(L, U)) :
    ((pullback f).map φ).app V (localPullbackOn f L U V h s) =
      localPullbackOn f M U V h (φ.app U s) :=
  FlatBaseChange.pull_naturality f h φ s

/-- Under the pullback isomorphism for the structure module, pulling a regular function on `U`
back to `V ≤ f ⁻¹ᵁ U` gives its image under `f.appLE U V h`. -/
theorem unit_localPullbackOn (r : Γ(X, U)) :
    (pullbackStructureModuleIso f).hom.app V (localPullbackOn f (structureModule X) U V h r) =
      f.appLE U V h r := by
  have e : (pullbackStructureModuleIso f).hom.app (f ⁻¹ᵁ U)
      (localPullback f (structureModule X) U r) = f.app U r :=
    congrArg (fun a : structureModule X ⟶ (pushforward f).obj (structureModule Y) =>
      a.app U r) (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        f.toRingCatSheafHom)
  unfold localPullbackOn
  rw [app_res]
  exact congrArg (Y.presheaf.map (homOfLE h).op) e

/-- On the full preimage the extra restriction is the identity by `Functor.map_id`. -/
theorem localPullbackOn_self (s : Γ(L, U)) :
    localPullbackOn f L U (f ⁻¹ᵁ U) le_rfl s = localPullback f L U s := by
  simp [localPullbackOn]

/-- For equal scheme maps `f = f'`, the pullback comparison carries the pullback along `f` of a
section on `U` to its pullback along `f'` on the same `V ≤ f ⁻¹ᵁ U`. -/
theorem congr_localPullbackOn {f' : Y ⟶ X} (e : f = f') (s : Γ(L, U)) :
    ((pullbackCongr e).hom.app L).app V (localPullbackOn f L U V h s) =
      localPullbackOn f' L U V (e ▸ h) s := by
  subst f'
  rfl

/-- Under the identity pullback isomorphism, pulling back along the identity to a smaller open
is restriction. -/
theorem id_localPullbackOn (e : U' ≤ U) (s : Γ(L, U)) :
    ((pullbackId X).hom.app L).app U' (localPullbackOn (𝟙 X) L U U' e s) =
      L.presheaf.map (homOfLE e).op s := by
  have k := unit_conjugateEquiv Adjunction.id
    (pullbackPushforwardAdjunction (𝟙 X)) (pullbackId X).hom L
  rw [conjugateEquiv_pullbackId_hom] at k
  have hk : ((pullbackId X).hom.app L).app U (localPullback (𝟙 X) L U s) = s :=
    (congrArg (fun a => Scheme.Modules.Hom.app a U s) k).symm
  unfold localPullbackOn
  rw [app_res]
  exact congrArg (L.presheaf.map (homOfLE e).op) hk

/-- For `V ≤ f ⁻¹ᵁ U` and `W ≤ g ⁻¹ᵁ V`, the inverse composition comparison sends the pullback
to `W` along `g ≫ f` to the successive pullbacks through `V`. This restricts
`PullSections.pullbackComp_inv_app_localPullback` to `W`. -/
theorem comp_inv_localPullbackOn (g : Z ⟶ Y) (k : W ≤ g ⁻¹ᵁ V) (s : Γ(L, U)) :
    ((pullbackComp g f).inv.app L).app W
      (localPullbackOn (g ≫ f) L U W (fun _ hx => h (k hx)) s) =
    localPullbackOn g _ V W k (localPullbackOn f L U V h s) := by
  have he := PullSections.pullbackComp_inv_app_localPullback g f L U s
  conv_rhs => arg 6; unfold localPullbackOn
  rw [localPullbackOn_res]
  unfold localPullbackOn
  rw [app_res, he]
  rfl

/-- For `V ≤ f ⁻¹ᵁ U` and `W ≤ g ⁻¹ᵁ V`, the composition comparison sends the successive
pullbacks through `V` to the pullback along `g ≫ f` on `W`. -/
theorem comp_hom_localPullbackOn (g : Z ⟶ Y) (k : W ≤ g ⁻¹ᵁ V) (s : Γ(L, U)) :
    ((pullbackComp g f).hom.app L).app W
      (localPullbackOn g _ V W k (localPullbackOn f L U V h s)) =
    localPullbackOn (g ≫ f) L U W (fun _ hx => h (k hx)) s := by
  rw [← comp_inv_localPullbackOn, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

/-- For an open immersion `f` and `V ≤ f ⁻¹ᵁ U`, the restriction-to-pullback isomorphism sends
the section obtained by restriction to the image of `V` to its pullback on `V`. -/
theorem restrict_localPullbackOn [IsOpenImmersion f] (s : Γ(L, U)) :
    ((restrictFunctorIsoPullback f).hom.app L).app V
      ((L.restrictAppIso f V).inv (L.presheaf.map (homOfLE
        (show f ''ᵁ V ≤ U from by rintro _ ⟨y, hy, rfl⟩; exact h hy)).op s)) =
    localPullbackOn f L U V h s := by
  have e := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction f)
    (pullbackPushforwardAdjunction f) L
  have he : ((restrictFunctorIsoPullback f).hom.app L).app (f ⁻¹ᵁ U)
      ((L.restrictAppIso f _).inv (L.presheaf.map (homOfLE (f.image_preimage_le U)).op s)) =
      localPullback f L U s :=
    congrArg (fun a => Scheme.Modules.Hom.app a U s) e
  unfold localPullbackOn
  rw [← he, ← app_res]
  change _ = ((restrictFunctorIsoPullback f).hom.app L).app V
    (L.presheaf.map _ (L.presheaf.map _ s))
  conv_rhs => arg -1; rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

end MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
