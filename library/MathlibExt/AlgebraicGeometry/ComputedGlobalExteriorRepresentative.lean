/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorComparison
public import MathlibExt.AlgebraicGeometry.DerivedArtinAtlasModels
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.Factorizations.CM5b

/-!
# A cochain representative of the global exterior comparison

This module implements `computed_global_exterior_representative`: a cochain representative of
the computed map from global sections of the cotangent exterior square to the shifted weight-two
de Rham complex. Its Noetherian, Artin and local finite presentation hypotheses are those of the
stated request; the construction does not use them.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedArtinAtlasModels
open MathlibExt.AlgebraicGeometry.DerivedStackFibreModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedCotangentDifferentials
open MathlibExt.AlgebraicGeometry.DerivedMonoidalCoherenceModels
open MathlibExt.AlgebraicGeometry.DerivedSymplecticContractions
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedGlobalMixedModels
open MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
open MathlibExt.AlgebraicGeometry.DerivedCoherentExteriorDiagrams
open MathlibExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorComparison
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

namespace WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

universe u

attribute [local instance] HasDerivedCategory.standard

open CochainComplex.cm5b in
private theorem exists_weight_inverse {k : Type u} [CommRing k]
    {J : Type (u + 1)} [Category.{u} J] {D : J ⥤ GlobalComplex k}
    (R : ComplexDiagramReplacement D) {Y : GlobalComplex k} (f : limit R.diagram ⟶ Y)
    [hf : QuasiIso ((coefficientWeightFunctor k).map f)] :
    ∃ g : Y ⟶ limit R.diagram, DerivedCategory.Q.map ((coefficientWeightFunctor k).map g) =
      inv (DerivedCategory.Q.map ((coefficientWeightFunctor k).map f)) := by
  have hweight {A B : GlobalComplex k} (a : A ⟶ B) :
      QuasiIso ((coefficientWeightFunctor k).map a) ↔ QuasiIso a := by
    unfold coefficientWeightFunctor globalToCoefficients
    rw [Functor.comp_map, CochainComplex.quasiIso_shift_iff,
      HomologicalComplex.quasiIso_map_iff_of_preservesHomology]
  -- Factor f as a trivial monomorphism followed by a split quasi-isomorphism.
  let K := limit R.diagram
  have hi : QuasiIso (i f) := by
    rw [← quasiIso_iff_comp_right _ (p K Y), fac]
    exact (hweight f).mp hf
  -- Extend the limit cone along the constant diagram at i f to retract i f.
  obtain ⟨π, hπ⟩ := R.fibrant _ _ ((Functor.const J).map (i f))
    (fun _ ↦ ⟨inferInstanceAs (Mono (i f)), hi⟩) (limit.cone R.diagram).π
  let r := limit.lift R.diagram ⟨_, π⟩
  have hr : i f ≫ r = 𝟙 K := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, Category.id_comp, limit.lift_π]
    exact NatTrans.congr_app hπ j
  -- After localization the section of p is its inverse.
  let F := coefficientWeightFunctor k ⋙ DerivedCategory.Q
  have : IsIso (F.map (p K Y)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ((hweight (p K Y)).mpr inferInstance)
  let s := (homotopyEquiv K Y).inv
  have hs : s ≫ p K Y = 𝟙 Y := biprod.inr_snd
  have hfs : F.map (f ≫ s) = F.map (i f) := by
    rw [← cancel_mono (F.map (p K Y)), ← F.map_comp, ← F.map_comp,
      Category.assoc, hs, Category.comp_id, fac]
  refine ⟨s ≫ r, IsIso.eq_inv_of_hom_inv_id ?_⟩
  change F.map f ≫ F.map (s ≫ r) = 𝟙 _
  rw [← F.map_comp, ← Category.assoc, F.map_comp, hfs, ← F.map_comp, hr, F.map_id]

set_option linter.unusedVariables false in
/-- Construct a native cochain representative of the already computed injective global exterior map.
-/
def computed_global_exterior_representative (k : Type u) [CommRing k] [Algebra ℚ k]
    [IsNoetherianRing k] (Q : AlgebraReplacementFunctor k) (D : AffineDRSystem Q)
    (NC : NegativeCyclicDiagram D.functor (2 : ℤ))
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N) (M : AffineModuleFibration N S)
    (U : RegularUnitSystem M) (R : RawModuleRealization M) (L : CochainLiftModel k)
    (X : DerivedStack Q) (geometric : IsDerivedArtin X) (lfp : IsLocallyOfFinitePresentationStack X)
    (G : QCohEnhancement M U X.functor) (CY : CotangentContext R G)
    (H : CoherentMonoidalEnhancement G) (E : ExteriorSquare H CY.cotangent.object)
    (B : UniversalExteriorFamilies D L X.functor G CY H E) (C : CoherentExteriorCone B)
    (FF : GlobalNCModel D 2 NC X.functor)
    (FP : GlobalNCModel D 2 NC (affineParameterPrestack Q X.functor))
    [PreservesLimit FP.ordinary.diagram (coefficientWeightFunctor k)]
    [QuasiIso (coefficientWeightPullback (affineParameterPoint Q X.functor) FF FP)] :
    GlobalExteriorRepresentative C FF FP := by
  have h := exists_weight_inverse FF.ordinary
    (weightPullback (affineParameterPoint Q X.functor) FF FP)
    (hf := ‹QuasiIso (coefficientWeightPullback (affineParameterPoint Q X.functor) FF FP)›)
  refine ⟨parameterExteriorComparison C FP ≫ (coefficientWeightFunctor k).map h.choose, ?_⟩
  exact (DerivedCategory.Q.map_comp _ _).trans
    (congrArg (DerivedCategory.Q.map (parameterExteriorComparison C FP) ≫ ·) h.choose_spec)

end WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
