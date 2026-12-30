/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HiggsRealizationSquare
public import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeSmoothBundleSectionCalculus
public import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeSmoothBundleSectionGluing
public import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeSmoothBundleSectionMultiplication
import MathlibExt.AlgebraicGeometry.HiggsReconstructionIsomorphisms
import MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels

/-!
# Realizing a holomorphic Higgs module

Use a finite family of presentations for both the scalar-extension isomorphism
and the matrices of one-forms. The action of the original Higgs field in every
frame determines these matrices, and its sheaf square gives integrability.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.CoordinateFormIntegrals
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicSheafHiggsModels
open MathlibExt.AlgebraicGeometry.HolomorphicSmoothScalarModels
open MathlibExt.AlgebraicGeometry.CoherentKahlerHiggsStability
open MathlibExt.AlgebraicGeometry.HiggsSmoothRealizationModels
open MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels
open MathlibExt.AlgebraicGeometry.HiggsReconstructionIsomorphisms
open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- The actual sheaf Higgs object admits finite holomorphic frames and the same native smooth scalar realization. -/
@[expose] public noncomputable
def native_holomorphic_higgs_realization [CompactSpace M] [T2Space M] [SecondCountableTopology M]
    (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
    (T : TensorAssociatorSource (n := n) (M := M)) (W : CotangentWedgeSource (n := n) (M := M))
    (E : HiggsModule T W) : HiggsRealization S E := by
  let F := HiggsPresentationFrames.Frames.ofLocallyFree E.locallyFree
  letI := native_smooth_bundle_section_calculus F.bundle 0
  letI := native_smooth_bundle_section_multiplication F.bundle
  letI := native_smooth_bundle_section_gluing F.bundle
  let P : SmoothModuleRealization (r := E.rank) S E.module :=
    ⟨F.bundle, inferInstance, inferInstance, inferInstance, F.comparison S⟩
  let H : HolomorphicHiggsField F.bundle := {
    holomorphicBundle := fun i j ↦ (F.change_smooth i j).1
    theta := fun i ↦ F.field i E.theta
    holomorphic := fun i a ↦ F.field_holomorphic i E.theta a
    transition := fun i j x hx u ↦ F.field_transition i E.theta j x hx u
    integrable := fun i x hx u v ↦ F.field_integrable i T W E.theta E.integrable x hx u v }
  refine {
    physical := P
    geometry := H
    coordinates := fun i ↦ (F.frame i).coordinates
    coordinates_normalized := ?_
    tensorCoordinates := fun i _ a p ↦ F.tensorCoords (holomorphicOmega p) i a
    tensor_normalized := fun i _ a p s α j ↦ F.tensor_pure (holomorphicOmega p) i a s α j
    theta_normalized := fun i _ a s x u j ↦ F.field_apply i E.theta a s x u j }
  intro i U a s x j
  have he := F.coordinate_unit i S a s x
  rw [← F.comparison_hom S] at he
  exact congrFun he.symm j
