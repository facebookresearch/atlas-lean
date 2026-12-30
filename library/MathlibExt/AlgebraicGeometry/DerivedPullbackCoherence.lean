/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ActualSchemeDerivedPullback
public import MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence
import MathlibExt.CategoryTheory.Functor.Derived.CounitOfResolution
import MathlibExt.CategoryTheory.Localization.ComparisonOfReplacement

/-!
# Coherence of derived pullback

The unit and associativity laws are forced by the normalization on cochain complexes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.FourierMukai

namespace MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence

attribute [local instance] HasDerivedCategory.standard

universe u

variable {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)

set_option backward.isDefEq.respectTransparency false

private abbrev cochainPull := (Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)

private lemma comp_assoc (P : Cochains W) :
    (compositionComplexIso f g (pulledComplex h P)).hom ≫
      (compositionComplexIso (f ≫ g) h P).hom ≫
      eqToHom (congrArg (fun m : X ⟶ W => pulledComplex m P) (Category.assoc f g h)) =
    (cochainPull f).map (compositionComplexIso g h P).hom ≫
      (compositionComplexIso f (g ≫ h) P).hom := by
  ext i : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f,
    HomologicalComplex.comp_f]
  have e := congr_app (pseudofunctor_associativity f g h) (P.X i)
  simp only [NatTrans.comp_app, whiskerRight_app, associator_hom_app, whiskerLeft_app,
    Category.id_comp, eqToHom_app] at e
  change (pullbackComp f g).hom.app _ ≫ (pullbackComp (f ≫ g) h).hom.app _ ≫ eqToHom _ =
    (Scheme.Modules.pullback f).map ((pullbackComp g h).hom.app _) ≫
      (pullbackComp f (g ≫ h)).hom.app _
  rw [← cancel_epi ((Scheme.Modules.pullback f).map ((pullbackComp g h).inv.app (P.X i))),
    ← cancel_epi ((pullbackComp f (g ≫ h)).inv.app (P.X i))]
  simp only [← Category.assoc, ← map_comp, Iso.inv_hom_id_app, map_id, Category.id_comp] at e ⊢
  rw [e, eqToHom_trans, eqToHom_refl]

variable [HasDerivedPullbacks.{u}]

private lemma counit_eqToHom {a b : X ⟶ Y} (e : a = b) (P : Cochains Y) :
    eqToHom (congrArg (fun m : X ⟶ Y => (derivedPullback m).obj (DerivedCategory.Q.obj P)) e) ≫
      (derivedPullbackCounit b).app P = (derivedPullbackCounit a).app P ≫
        DerivedCategory.Q.map (eqToHom (congrArg (fun m : X ⟶ Y => pulledComplex m P) e)) := by
  subst b
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, map_id]
  exact (Category.comp_id _).symm

variable (c : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), CompositionData f g)

private lemma assoc (K : D W) :
    (c f g).comparison.hom.app ((derivedPullback h).obj K) ≫
      (c (f ≫ g) h).comparison.hom.app K ≫
      eqToHom (congrArg (fun m : X ⟶ W => (derivedPullback m).obj K) (Category.assoc f g h)) =
    (derivedPullback f).map ((c g h).comparison.hom.app K) ≫
      (c f (g ≫ h)).comparison.hom.app K := by
  let a := whiskerLeft (derivedPullback h) (c f g).comparison.hom ≫
    (c (f ≫ g) h).comparison.hom ≫ eqToHom (congrArg derivedPullback (Category.assoc f g h))
  let b := whiskerRight (c g h).comparison.hom (derivedPullback f) ≫
    (c f (g ≫ h)).comparison.hom
  suffices a = b by
    simpa only [a, b, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, eqToHom_app]
      using congr_app this K
  apply (derivedPullback (f ≫ g ≫ h)).leftDerived_ext (derivedPullbackCounit _) (quasiIso W)
  ext P
  simp only [a, b, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, eqToHom_app,
    Category.assoc]
  rw [counit_eqToHom (Category.assoc f g h)]
  rw [← Category.assoc _ ((derivedPullbackCounit _).app P), (c (f ≫ g) h).normalization,
    (c f (g ≫ h)).normalization, Category.assoc]
  have hn := (c f g).comparison.hom.naturality ((derivedPullbackCounit h).app P)
  dsimp only [Functor.comp_map] at hn
  simp only [Category.assoc]
  erw [← Category.assoc ((c f g).comparison.hom.app _), ← hn, Category.assoc,
    ← Category.assoc _ ((derivedPullbackCounit (f ≫ g)).app _), (c f g).normalization,
    ← Category.assoc ((derivedPullback f).map ((c g h).comparison.hom.app _)),
    ← (derivedPullback f).map_comp, (c g h).normalization]
  simp only [map_comp, Category.assoc]
  have hn' := (derivedPullbackCounit f).naturality (compositionComplexIso g h P).hom
  dsimp only [Functor.comp_map, pullbackSource] at hn'
  erw [← Category.assoc _ ((derivedPullbackCounit f).app (pulledComplex (g ≫ h) P)), hn',
    Category.assoc ((derivedPullbackCounit f).app _)]
  erw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, comp_assoc f g h,
    DerivedCategory.Q.map_comp]
  rfl

omit [HasDerivedPullbacks] in
private lemma comp_id_left (P : Cochains Y) :
    (compositionComplexIso (𝟙 X) f P).hom ≫
      eqToHom (congrArg (fun m : X ⟶ Y => pulledComplex m P) (Category.id_comp f)) =
    (identityComplexIso X (pulledComplex f P)).hom := by
  ext i : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f]
  have e := congr_app (pseudofunctor_right_unitality f) (P.X i)
  simp only [NatTrans.comp_app, whiskerLeft_app, rightUnitor_hom_app, eqToHom_app] at e
  change (pullbackComp (𝟙 X) f).hom.app (P.X i) ≫ eqToHom _ = (pullbackId X).hom.app _
  rw [← cancel_epi ((pullbackComp (𝟙 X) f).inv.app (P.X i)), Iso.inv_hom_id_app_assoc]
  exact e.symm

omit [HasDerivedPullbacks] in
private lemma comp_id_right (P : Cochains Y) :
    (compositionComplexIso f (𝟙 Y) P).hom ≫
      eqToHom (congrArg (fun m : X ⟶ Y => pulledComplex m P) (Category.comp_id f)) =
    (cochainPull f).map (identityComplexIso Y P).hom := by
  ext i : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f]
  have e := congr_app (pseudofunctor_left_unitality f) (P.X i)
  simp only [NatTrans.comp_app, whiskerRight_app, leftUnitor_hom_app, eqToHom_app] at e
  change (pullbackComp f (𝟙 Y)).hom.app (P.X i) ≫ eqToHom _ =
    (Scheme.Modules.pullback f).map ((pullbackId Y).hom.app _)
  rw [← cancel_epi ((pullbackComp f (𝟙 Y)).inv.app (P.X i)), Iso.inv_hom_id_app_assoc]
  exact e.symm

variable (d : ∀ X : Scheme.{u}, IdentityData X)

private lemma left_id (K : D Y) :
    (c (𝟙 X) f).comparison.hom.app K ≫
      eqToHom (congrArg (fun m : X ⟶ Y => (derivedPullback m).obj K) (Category.id_comp f)) =
    (d X).comparison.hom.app ((derivedPullback f).obj K) := by
  let a := (c (𝟙 X) f).comparison.hom ≫ eqToHom (congrArg derivedPullback (Category.id_comp f))
  let b := whiskerLeft (derivedPullback f) (d X).comparison.hom
  suffices a = b by
    simpa only [a, b, NatTrans.comp_app, whiskerLeft_app, eqToHom_app] using congr_app this K
  apply (derivedPullback f).leftDerived_ext (derivedPullbackCounit f) (quasiIso Y)
  ext P
  simp only [a, b, NatTrans.comp_app, whiskerLeft_app, eqToHom_app, Category.assoc]
  have hn := (d X).comparison.hom.naturality ((derivedPullbackCounit f).app P)
  dsimp only [Functor.id_map] at hn
  erw [counit_eqToHom (Category.id_comp f), ← Category.assoc, (c (𝟙 X) f).normalization,
    ← hn, (d X).normalization, Category.assoc, Category.assoc, ← DerivedCategory.Q.map_comp,
    comp_id_left f]
  rfl

private lemma right_id (K : D Y) :
    (c f (𝟙 Y)).comparison.hom.app K ≫
      eqToHom (congrArg (fun m : X ⟶ Y => (derivedPullback m).obj K) (Category.comp_id f)) =
    (derivedPullback f).map ((d Y).comparison.hom.app K) := by
  let a := (c f (𝟙 Y)).comparison.hom ≫ eqToHom (congrArg derivedPullback (Category.comp_id f))
  let b := whiskerRight (d Y).comparison.hom (derivedPullback f)
  suffices a = b by
    simpa only [a, b, NatTrans.comp_app, whiskerRight_app, eqToHom_app] using congr_app this K
  apply (derivedPullback f).leftDerived_ext (derivedPullbackCounit f) (quasiIso Y)
  ext P
  simp only [a, b, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, eqToHom_app,
    Category.assoc]
  have hn := (derivedPullbackCounit f).naturality (identityComplexIso Y P).hom
  dsimp only [Functor.comp_map, pullbackSource] at hn
  erw [counit_eqToHom (Category.comp_id f), ← Category.assoc, (c f (𝟙 Y)).normalization,
    (d Y).normalization, map_comp, Category.assoc, Category.assoc, Category.assoc, hn,
    ← DerivedCategory.Q.map_comp, comp_id_right f]

end MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence

namespace MathlibExt.AlgebraicGeometry.FourierMukai

attribute [local instance] HasDerivedCategory.standard

-- The locally semifree replacement is available for small schemes.
set_option linter.concreteInstances false in
/-- Given derived pullbacks, the counit for a morphism of small schemes is invertible on
any cochain complex whose stalks are K-projective. -/
public theorem isIso_derivedPullbackCounit_of_stalkwiseKProjective [HasDerivedPullbacks.{0}]
    {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Cochains Y} (hK : StalkwiseKProjective K) :
    IsIso ((derivedPullbackCounit f).app K) := by
  let Q : Cochains Y ⥤ D Y := DerivedCategory.Q
  let σ := locallySemifreeπ Y
  have hQ := Localization.inverts Q (quasiIso Y)
  have hi (P : Cochains Y) : IsIso (Q.map (σ.app P)) := hQ _ (quasiIso_locallySemifreeπ Y P)
  have : ∀ P, IsIso ((whiskerRight σ Q).app P) := hi
  have := NatIso.isIso_of_isIso_app (whiskerRight σ Q)
  have := quasiIso_locallySemifreeπ Y K
  have : IsIso ((pullbackSource f).map (σ.app K)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (quasiIso_pullback_of_stalkwiseKProjective f _ (stalkwiseKProjective_locallySemifree K) hK)
  exact isIso_leftDerivedCounit_of_resolution (W := quasiIso Y) (derivedPullbackCounit f)
    Q.leftUnitor (pullbackSource f).leftUnitor (derivedPullbackCounit f) (by intro; simp) σ
    ((MorphismProperty.IsInvertedBy.iff_of_iso _ (asIso (whiskerRight σ Q) ≪≫ Q.leftUnitor)).mpr hQ)
    (SchemeDerivedCotangentPullbacks.locallySemifree_pullback_inverts f) K

end MathlibExt.AlgebraicGeometry.FourierMukai

namespace MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence

attribute [local instance] HasDerivedCategory.standard

variable [HasDerivedPullbacks.{0}]

set_option linter.concreteInstances false in
private def identity (X : Scheme.{0}) : IdentityData X := by
  let Q : Cochains X ⥤ D X := DerivedCategory.Q
  let e : cochainPull (𝟙 X) ⟶ 𝟭 (Cochains X) :=
    (pullbackId X).hom.mapHomologicalComplex (.up ℤ)
  let α : Q ⋙ derivedPullback (𝟙 X) ⟶ Q := derivedPullbackCounit _ ≫ whiskerRight e Q
  have hi (P : Cochains X) (hP : StalkwiseKProjective P) : IsIso (α.app P) := by
    exact IsIso.comp_isIso' (isIso_derivedPullbackCounit_of_stalkwiseKProjective (𝟙 X) hP)
      (Q.map_isIso (identityComplexIso X P).hom)
  have H := Localization.exists_iso_of_replacement (Q := Q) (B := 𝟭 (D X)) (quasiIso X)
    (locallySemifreeπ X) (quasiIso_locallySemifreeπ X) α (𝟙 Q)
    (fun P => hi _ (stalkwiseKProjective_locallySemifree P)) (fun _ => IsIso.id _)
  exact ⟨H.choose, fun P => (Category.comp_id _).symm.trans (H.choose_spec P)⟩

set_option linter.concreteInstances false in
private def composition {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) : CompositionData f g := by
  let Q : Cochains X ⥤ D X := DerivedCategory.Q
  let e : cochainPull g ⋙ cochainPull f ⟶ cochainPull (f ≫ g) :=
    (pullbackComp f g).hom.mapHomologicalComplex (.up ℤ)
  let α : DerivedCategory.Q ⋙ derivedPullback g ⋙ derivedPullback f ⟶ pullbackSource (f ≫ g) :=
    whiskerRight (derivedPullbackCounit g) (derivedPullback f) ≫
      whiskerLeft (cochainPull g) (derivedPullbackCounit f) ≫ whiskerRight e Q
  have hi (P : Cochains Z) (hP : StalkwiseKProjective P) : IsIso (α.app P) := by
    have := isIso_derivedPullbackCounit_of_stalkwiseKProjective g hP
    exact IsIso.comp_isIso' ((derivedPullback f).map_isIso ((derivedPullbackCounit g).app P))
      (IsIso.comp_isIso' (isIso_derivedPullbackCounit_of_stalkwiseKProjective f (hP.pullback g))
        (Q.map_isIso (compositionComplexIso f g P).hom))
  have H := Localization.exists_iso_of_replacement (quasiIso Z) (locallySemifreeπ Z)
    (quasiIso_locallySemifreeπ Z) α (derivedPullbackCounit (f ≫ g))
    (fun P => hi _ (stalkwiseKProjective_locallySemifree P))
    (fun P => isIso_derivedPullbackCounit_of_stalkwiseKProjective _
      (stalkwiseKProjective_locallySemifree P))
  exact ⟨H.choose, H.choose_spec⟩

end MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence

namespace WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

open MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence

variable [MathlibExt.AlgebraicGeometry.FourierMukai.HasDerivedPullbacks.{0}]

-- Retain the concrete source class from the requested statement.
set_option linter.concreteInstances false in
/-- Derived pullbacks are pseudofunctorial: their identity and composition comparisons,
normalized by the native cochain counits, satisfy the associativity and unit laws. This
provides the `Coherence` input of the determinant transitions. -/
public def derivedPullbackCoherence :
    MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence.Coherence.{0} where
  identity := identity
  composition := composition
  associativity f g h := assoc f g h composition
  left_identity f := left_id f composition identity
  right_identity f := right_id f composition identity

end WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
