/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules
import MathlibExt.AlgebraicGeometry.DerivedPullbackCoherence
import MathlibExt.CategoryTheory.Functor.LeftDerivedResolution
import MathlibExt.CategoryTheory.Localization.ComparisonOfReplacement

/-!
# Derived affine pullback of the tilde functor

A single free-cell resolution computes both derived functors. Its image under tilde
has K-projective stalks, even for an unbounded complex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.AffineCoefficientModules

namespace MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules

attribute [local instance] HasDerivedCategory.standard

open HomologicalComplex CochainComplex.SemiFree

variable (R : CommRingCat.{0})

private lemma projective_stalk_tilde_free (x : Spec R) (I : Type) :
    Projective ((stalkFunctor x).obj ((tilde.functor R).obj ((ModuleCat.free R).obj I))) := by
  let G := skyscraperFunctor x ⋙ moduleSpecΓFunctor (R := R)
  have : G.PreservesEpimorphisms := by
    constructor
    intro V W f hf
    apply (ModuleCat.epi_iff_surjective _).2
    choose g hg using (ModuleCat.epi_iff_surjective f).1 hf
    -- Skyscraper sections over the whole space lift pointwise.
    exact fun s => ⟨fun h => g (s h), funext fun h => hg (s h)⟩
  exact (tilde.adjunction.comp (stalkSkyscraperAdjunction x)).map_projective
    ((ModuleCat.free R).obj I) (by infer_instance)

private abbrev complexes := CochainComplex (ModuleCat.{0} R) ℤ

-- Performing the cell construction in a functor category makes the replacement natural in K.
private def evaluations : CochainComplex (complexes R ⥤ ModuleCat.{0} R) ℤ where
  X := eval _ _
  d := dNatTrans _ _
  shape i j h := NatTrans.ext (funext fun K => K.shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun K => K.d_comp_d i j k)

private def freeFamily (A : complexes R ⥤ ModuleCat.{0} R) :
    Σ T : complexes R ⥤ ModuleCat.{0} R, T ⟶ A :=
  ⟨A ⋙ CategoryTheory.forget _ ⋙ ModuleCat.free R, whiskerLeft A (ModuleCat.adj R).counit⟩

private def replace : complexes R ⥤ complexes R :=
  (colimit (sequence (freeFamily R) (evaluations R))).asFunctor

private def projection : replace R ⟶ 𝟭 _ :=
  complexOfFunctorsToFunctorToComplex.map (augmentation (freeFamily R) (evaluations R))

private lemma quasiIso_projection (K : complexes R) : QuasiIso ((projection R).app K) :=
  quasiIso_map_augmentation (freeFamily R) (evaluations R) ((CategoryTheory.evaluation _ _).obj K)
    (fun A => inferInstanceAs (Epi ((ModuleCat.adj R).counit.app (A.obj K))))

private lemma isKProjective_replace (K : complexes R) :
    CochainComplex.IsKProjective ((replace R).obj K) :=
  isKProjective_map_colimit (freeFamily R) (evaluations R) ((CategoryTheory.evaluation _ _).obj K)
    (fun A => inferInstanceAs (Projective ((ModuleCat.free R).obj (A.obj K))))

private lemma stalkwiseKProjective_tilde_replace (K : complexes R) :
    StalkwiseKProjective (tildeComplex R ((replace R).obj K)) := by
  intro x
  exact isKProjective_map_colimit (freeFamily R) (evaluations R)
    ((CategoryTheory.evaluation _ _).obj K ⋙ tilde.functor R ⋙ stalkFunctor x)
    (fun A => projective_stalk_tilde_free R x (A.obj K))

variable {R S : CommRingCat.{0}} (g : R ⟶ S)

private lemma scalar_map_isIso {P K : complexes R} (a : P ⟶ K)
    [P.IsKProjective] [K.IsKProjective] [QuasiIso a] :
    IsIso ((scalarExtensionSource g).map a) := by
  let E := ModuleCat.extendScalars.{0} g.hom
  have : E.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} g.hom).left_adjoint_additive
  have h := (CochainComplex.IsKProjective.quasiIso_iff a).mp inferInstance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (homotopyEquivalences_le_quasiIso _ _ _ (E.homotopyEquivalences_mapHomologicalComplex_map a h))

set_option linter.concreteInstances false in
private lemma scalar_counit_isIso [HasDerivedScalarExtensions.{0}] (K : complexes R) :
    IsIso ((derivedScalarExtensionCounit g).app ((replace R).obj K)) := by
  have h (P : complexes R) : IsIso ((scalarExtensionSource g).map
      ((projection R).app ((replace R).obj P))) := by
    have := isKProjective_replace R P
    have := isKProjective_replace R ((replace R).obj P)
    have := quasiIso_projection R ((replace R).obj P)
    exact scalar_map_isIso g (K := (replace R).obj P) ((projection R).app ((replace R).obj P))
  refine MathlibExt.LeftDerivedResolution.isIso_counit (W := ringQuasiIso R) _
    (derivedScalarExtensionCounit g) (replace R) (projection R) (quasiIso_projection R) ?_ h _
  intro P L a ha
  have : QuasiIso a := ha
  have := quasiIso_projection R P
  have := quasiIso_projection R L
  have : QuasiIso ((replace R).map a ≫ (projection R).app L) := by
    rw [(projection R).naturality]
    change QuasiIso ((projection R).app P ≫ a)
    infer_instance
  have := quasiIso_of_comp_right ((replace R).map a) ((projection R).app L)
  have := isKProjective_replace R P
  have := isKProjective_replace R L
  exact scalar_map_isIso g ((replace R).map a)

end MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules

namespace WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

open MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules

attribute [local instance] HasDerivedCategory.standard

variable [MathlibExt.AlgebraicGeometry.FourierMukai.HasDerivedPullbacks.{0}]
  [MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, CategoryTheory.Limits.PreservesFiniteLimits
    (_root_.AlgebraicGeometry.tilde.functor R)]

-- Keep the concrete source classes and the scalar-extension instance of the requested statement.
set_option linter.concreteInstances false in
/-- Derived pullback along `Spec g` of the affine coefficient functor is derived scalar
extension, normalized by the native cochain comparison. This provides the
`DerivedComparison` input of the determinant transitions. -/
public def derivedTildeComparison {R S : CommRingCat.{0}} (g : R ⟶ S) :
    MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules.DerivedComparison g := by
  let Q : complexes R ⥤ DerivedCategory (ModuleCat.{0} R) := DerivedCategory.Q
  let tR := (tilde.functor R).mapHomologicalComplex (.up ℤ)
  let tS := (tilde.functor S).mapHomologicalComplex (.up ℤ)
  let E := (ModuleCat.extendScalars.{0} g.hom).mapHomologicalComplex (.up ℤ)
  let f := Spec.map g
  let F := derivedPullback f
  let e : tR ⋙ (Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ) ⟶ E ⋙ tS :=
    (pullbackTildeIso g).hom.mapHomologicalComplex (.up ℤ)
  let T := E ⋙ tS ⋙ DerivedCategory.Q
  let α : Q ⋙ derivedTilde R ⋙ F ⟶ T := whiskerRight (derivedTildeFactors R).hom F ≫
    whiskerLeft tR (derivedPullbackCounit f) ≫ whiskerRight e DerivedCategory.Q
  let β : Q ⋙ derivedScalarExtension g ⋙ derivedTilde S ⟶ T :=
    whiskerRight (derivedScalarExtensionCounit g) (derivedTilde S) ≫
      whiskerLeft E (derivedTildeFactors S).hom
  have ha (K : complexes R) : IsIso (α.app ((replace R).obj K)) := by
    let P := (replace R).obj K
    exact IsIso.comp_isIso' (F.map_isIso ((derivedTildeFactors R).hom.app P))
      (IsIso.comp_isIso' (isIso_derivedPullbackCounit_of_stalkwiseKProjective f
        (stalkwiseKProjective_tilde_replace R K))
        (DerivedCategory.Q.map_isIso (cochainComparison g P).hom))
  have hb (K : complexes R) : IsIso (β.app ((replace R).obj K)) := by
    have := scalar_counit_isIso g K
    let P := (replace R).obj K
    exact IsIso.comp_isIso'
      ((derivedTilde S).map_isIso ((derivedScalarExtensionCounit g).app P))
      ((derivedTildeFactors S).app (scalarComplex g P)).isIso_hom
  have H := Localization.exists_iso_of_replacement (ringQuasiIso R) (projection R)
    (quasiIso_projection R) α β ha hb
  exact ⟨H.choose, fun P => (H.choose_spec P).symm⟩

end WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
