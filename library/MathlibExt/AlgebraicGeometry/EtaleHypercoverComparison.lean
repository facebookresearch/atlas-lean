/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleAmplitudeCocartesian
import MathlibExt.AlgebraicTopology.InitialEvaluationCylinder.Section
import MathlibExt.AlgebraicTopology.InitialSectionLifting.EvaluationLift

/-!
# Evaluation on augmented simplicial diagrams of schemes

The cone point is initial after passing to the opposite diagram. Evaluation there
identifies the full category of cocartesian sections with the fibre over the base scheme.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.GeneralCoefficientHyperdescentModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open GeneralArcCoverModels GeneralEtaleCoherentFamilies
open GeneralEtaleCoefficientModels GeneralEtalePullbackCoherence
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open MathlibExt.AlgebraicTopology.NativeInitialSectionModels
open MathlibExt.AlgebraicTopology.InitialSectionLifting
open MathlibExt.AlgebraicTopology.InitialEvaluationCylinder

/-- For a cocartesian fibration from a quasicategory over the lifted nerve of qcqs schemes
with arrows reversed, evaluation at the augmentation of any simplicial diagram over `X`
has a categorical inverse on the fibre over `X`. -/
public def HypercoverComparisonSource.ofCocartesian {X : QcqsScheme}
    (H : SimplicialObject (Over X)) {E : SSet.{2}} [SSet.Quasicategory E]
    {p : E ⟶ BaseSet} (hp : CocartesianFibration p) : HypercoverComparisonSource H p := by
  let q := augmentedBase H
  let ev : SectionFibreEvaluation p q augmentationVertex := by
    refine ⟨pullback.lift (sectionValue p q augmentationVertex)
      (SSet.stdSimplex.isTerminalObj₀.from _) ?_, pullback.lift_fst _ _ _⟩
    rw [SSet.comp_const, baseVertex, ← SSet.const_comp]
    ext n s
    exact s.property.1 n (𝟙 n) _
  letI : SSet.InnerFibration (Y := SSet.uliftFunctor.{2}.obj (nerve QcqsSchemeᵒᵖ)) p := hp.inner
  exact ⟨comparisonOfLifts ev (evaluation_lifts
    (WithTerminal.starTerminal (C := SimplexCategoryᵒᵖ)).op ev (fun s _ => hp.lift _))⟩

variable (Λ : Type) [Ring Λ]
  [∀ Y : _root_.AlgebraicGeometry.Scheme.{0},
    HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {Y Z : _root_.AlgebraicGeometry.Scheme.{0}} (f : Y ⟶ Z), EtalePullbackSource Λ f)
  (U : ∀ Y : _root_.AlgebraicGeometry.Scheme.{0},
    EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource Y)
  (C : CoefficientPseudofunctorSource Λ S U) (D : DerivedCoefficientFamily Λ S U C)

/-- Its fixed-amplitude counterpart uses the same actual initial evaluation. -/
public def native_amplitude_hypercover_comparison {X : QcqsScheme}
    (H : SimplicialObject (Over X)) (n : ℕ) :
    HypercoverComparisonSource H (amplitudeProjection Λ S U C D n) := by
  letI := D.quasicategory
  exact HypercoverComparisonSource.ofCocartesian H (native_amplitude_cocartesian Λ S U C D n)

end MathlibExt.AlgebraicGeometry.GeneralCoefficientHyperdescentModels
