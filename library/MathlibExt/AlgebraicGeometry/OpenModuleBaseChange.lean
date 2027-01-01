/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OpenDeligneSymbolSources
import MathlibExt.AlgebraicGeometry.OpenImmersionKInjectives
import MathlibExt.AlgebraicGeometry.SphericalTwists.TwistComparison
import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import MathlibExt.CategoryTheory.Localization.ComparisonOfReplacement
import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Open base change for modules and their derived direct images

The termwise mate uses the actual pullback and pushforward adjunctions. The two derived
comparisons with this termwise map agree on all complexes by localization.
-/

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Scheme.Modules Opposite

namespace MathlibExt.AlgebraicGeometry.FiniteCoverLocalComparison

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)

private lemma unit_on_open {A B : Scheme.{0}} (i : A ⟶ B) [IsOpenImmersion i] (M : B.Modules)
    (V : B.Opens) (h : V ≤ i.opensRange) :
    IsIso (((pullbackPushforwardAdjunction i).unit.app M).app V) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction i),
    Scheme.Modules.Hom.comp_app, restrictAdjunction_unit_app_app, pushforward_map_app]
  have e := (i.image_preimage_eq_opensRange_inf V).trans (inf_eq_right.mpr h)
  have : IsIso (homOfLE (i.image_preimage_le V)) := (eqToIso e).isIso_hom
  exact IsIso.comp_isIso' (M.presheaf.map_isIso (homOfLE (i.image_preimage_le V)).op)
    (Hom.isIso_iff_isIso_app.mp ((restrictFunctorIsoPullback i).app M).isIso_hom _)

/-- For a morphism `f` of small schemes, an open `U` of the target and any module `M` on the
source, the canonical mate from pullback of the direct image to direct image of the restriction
is invertible. -/
public theorem isIso_openBaseChangeMap (M : X.Modules) : IsIso (openBaseChangeMap f U M) := by
  let a := (pushforward f).map ((pullbackPushforwardAdjunction (f ⁻¹ᵁ U).ι).unit.app M)
  have ha : IsIso ((Scheme.Modules.pullback U.ι).map a) := by
    apply (NatIso.isIso_map_iff (restrictFunctorIsoPullback U.ι) a).mp
    apply Hom.isIso_iff_isIso_app.mpr
    intro V
    apply unit_on_open (f ⁻¹ᵁ U).ι M (f ⁻¹ᵁ (U.ι ''ᵁ V))
    rw [Scheme.Opens.opensRange_ι]
    exact f.preimage_mono ((U.ι.image_le_opensRange V).trans_eq U.opensRange_ι)
  unfold openBaseChangeMap
  dsimp only
  rw [Functor.map_comp]
  infer_instance

private def openBaseChangeIso :
    pushforward f ⋙ Scheme.Modules.pullback U.ι ≅
      Scheme.Modules.pullback (f ⁻¹ᵁ U).ι ⋙ pushforward (restrictedMap f U) := by
  let i := (f ⁻¹ᵁ U).ι
  let g := restrictedMap f U
  let a : pushforward f ⟶ Scheme.Modules.pullback i ⋙ pushforward g ⋙ pushforward U.ι :=
    whiskerRight (pullbackPushforwardAdjunction i).unit (pushforward f) ≫
    whiskerLeft (Scheme.Modules.pullback i) ((pushforwardComp i f).hom ≫
      (pushforwardCongr (restriction_square f U)).hom ≫ (pushforwardComp g U.ι).inv)
  let b : pushforward f ⋙ Scheme.Modules.pullback U.ι ⟶ Scheme.Modules.pullback i ⋙ pushforward g :=
    whiskerRight a (Scheme.Modules.pullback U.ι) ≫
      whiskerLeft (Scheme.Modules.pullback i ⋙ pushforward g)
        (pullbackPushforwardAdjunction U.ι).counit
  have : ∀ M, IsIso (b.app M) := isIso_openBaseChangeMap f U
  have := NatIso.isIso_of_isIso_app b
  exact asIso b

end MathlibExt.AlgebraicGeometry.FiniteCoverLocalComparison

private theorem coreplacement {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {Q : C ⥤ D} (W : MorphismProperty C) [Q.IsLocalization W] {S : C ⥤ C} (σ : 𝟭 C ⟶ S)
    (hσ : ∀ X, W (σ.app X)) {A B : D ⥤ E} {T : C ⥤ E} (α : T ⟶ Q ⋙ A) (β : T ⟶ Q ⋙ B)
    (ha : ∀ X, IsIso (α.app (S.obj X))) (hb : ∀ X, IsIso (β.app (S.obj X))) :
    ∃ e : A ≅ B, ∀ X, α.app X ≫ e.hom.app (Q.obj X) = β.app X := by
  obtain ⟨e, he⟩ := Localization.exists_iso_of_replacement (Q := Q.op) (A := B.op) (B := A.op)
    (S := S.op) W.op (NatTrans.op σ) (fun X => hσ X.unop) (NatTrans.op β) (NatTrans.op α)
    (fun X => by dsimp; infer_instance) (fun X => by dsimp; infer_instance)
  exact ⟨NatIso.unop e, fun X => congrArg Quiver.Hom.unop (he (op X))⟩

namespace MathlibExt.AlgebraicGeometry.OpenDeligneSymbolSources

open FiniteCoverLocalComparison FourierMukai DeterminantPullbackCoherence

attribute [local instance] HasDerivedCategory.standard

variable [HasDerivedPushforwards.{0}] {X Y : Scheme.{0}} (f : X ⟶ Y)

set_option linter.concreteInstances false in
private lemma push_unit_isIso (K : Cochains X) [K.IsKInjective] :
    IsIso ((derivedPushforwardUnit f).app K) := by
  have : (derivedPushforward f).IsRightDerivedFunctor
      (show (pushforward f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
        DerivedCategory.Q ⋙ derivedPushforward f from derivedPushforwardUnit f) (quasiIso X) :=
    derivedPushforward_isRightDerivedFunctor f
  exact RightDerivedKInjective.isIso_unit (pushforward f) (derivedPushforwardUnit f) K

variable [HasDerivedPullbacks.{0}]

set_option linter.concreteInstances false in
/-- Given derived pullbacks and direct images, open base change for any morphism of small
schemes is an isomorphism, normalized on every complex by the native module mate and the
derived units and counits. -/
public def derivedOpenBaseChange (U : Y.Opens) : DerivedOpenBaseChange f U := by
  let i := (f ⁻¹ᵁ U).ι
  let g := restrictedMap f U
  let A := derivedPushforward f ⋙ derivedPullback U.ι
  let B := derivedPullback i ⋙ derivedPushforward g
  let Q : Cochains X ⥤ D X := DerivedCategory.Q
  let T := pushforwardSource f ⋙ derivedPullback U.ι
  let m := NatIso.mapHomologicalComplex (openBaseChangeIso f U) (.up ℤ)
  let α : T ⟶ Q ⋙ A := whiskerRight (derivedPushforwardUnit f) (derivedPullback U.ι)
  let c := asIso (derivedPullbackCounit i)
  let β : T ⟶ Q ⋙ B :=
    whiskerLeft ((pushforward f).mapHomologicalComplex (.up ℤ)) (derivedPullbackCounit U.ι) ≫
      whiskerRight m.hom DerivedCategory.Q ≫
      whiskerLeft ((Scheme.Modules.pullback i).mapHomologicalComplex (.up ℤ))
        (derivedPushforwardUnit g) ≫ whiskerRight c.inv (derivedPushforward g)
  let I := CochainComplex.kInjectiveResolutionFunctor.{0} X.Modules
  have ha (K : Cochains X) : IsIso (α.app (I.obj K)) := by
    have := push_unit_isIso f (I.obj K)
    exact (derivedPullback U.ι).map_isIso ((derivedPushforwardUnit f).app (I.obj K))
  have hb (K : Cochains X) : IsIso (β.app (I.obj K)) := by
    let P := I.obj K
    have : CochainComplex.IsKInjective (pulledComplex i P) :=
      isKInjective_pullback_of_isOpenImmersion i P
    exact IsIso.comp_isIso' ((asIso (derivedPullbackCounit U.ι)).app
      (pushedComplex f P)).isIso_hom (IsIso.comp_isIso' (DerivedCategory.Q.map_isIso (m.hom.app P))
      (IsIso.comp_isIso' (push_unit_isIso g (pulledComplex i P))
        ((derivedPushforward g).map_isIso (c.inv.app P))))
  have H := coreplacement (quasiIso X) (CochainComplex.kInjectiveResolutionInclusion.{0} X.Modules)
    (fun K => CochainComplex.kInjectiveResolutionInclusion_quasiIso.{0} X.Modules K) α β ha hb
  refine ⟨fun K => m.hom.app K, fun _ _ => rfl, H.choose, fun K => ?_⟩
  change α.app K ≫ H.choose.hom.app (Q.obj K) ≫ (derivedPushforward g).map (c.hom.app K) = _
  rw [← Category.assoc, H.choose_spec]
  change ((derivedPullbackCounit U.ι).app (pushedComplex f K) ≫
      DerivedCategory.Q.map (m.hom.app K) ≫
      (derivedPushforwardUnit g).app (pulledComplex i K) ≫
      (derivedPushforward g).map (c.inv.app K)) ≫ (derivedPushforward g).map (c.hom.app K) = _
  erw [Category.assoc, Category.assoc, Category.assoc, ← (derivedPushforward g).map_comp,
    Iso.inv_hom_id_app, map_id, Category.comp_id]
  rfl

end MathlibExt.AlgebraicGeometry.OpenDeligneSymbolSources
