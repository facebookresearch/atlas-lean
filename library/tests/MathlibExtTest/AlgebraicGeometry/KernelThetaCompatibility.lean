/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.KernelThetaCompatibility

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels

open CategoryTheory TopologicalSpace Opposite
open KahlerClassGeometry SmoothHarmonicBundleGeometry
open HarmonicHorizontalSheaves HarmonicReconstructionInterfaces HarmonicHolomorphicModuleModels
open HarmonicHolomorphicFrameModels HolomorphicCotangentModuleModels HolomorphicSheafHiggsModels
open HiggsSmoothRealizationModels HolomorphicSmoothScalarModels
open HarmonicHolomorphicSectionKernels HolomorphicCoefficientSheaves ManifoldDifferentialForms
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
  (T : TensorAssociatorSource (n := n) (M := M)) (W : CotangentWedgeSource (n := n) (M := M))
  (E : HiggsModule T W) (R : HiggsRealization S E) (h : HermitianMetric R.physical.bundle)
  (C : ConnectionRealization R.physical.bundle
    (reconstructedConnection R.physical.bundle h R.geometry.value))
  [SectionCalculus R.physical.bundle (unitaryPart R.physical.bundle h C.connection)]
  [BarMultiplicationCalculus R.physical.bundle h C.connection]
  [KernelSheafCondition R.physical.bundle h C.connection]
  (H : HarmonicHiggsModel R.physical.bundle h C.connection)

example (U : Opens M) (s : E.module.val.obj (op U)) (i : Fin R.physical.bundle.count)
    (a : U ≤ frameOpen R.physical.bundle i) (y : U) (j : Fin E.rank) :
    coordinateSection R.physical.bundle i U
      (((comparisonToKernel S T W E R h C).val.app (op U)).hom s).val y.val j =
      (R.coordinates i U a s j).val y := by
  rw [comparisonToKernel_apply, R.coordinates_normalized]

example (U : Opens M) (s : E.module.val.obj (op U)) :
    (H.theta.val.app (op U)).hom (((comparisonToKernel S T W E R h C).val.app (op U)).hom s) =
      ((HolomorphicSheafHiggsModels.tensorMap (comparisonToKernel S T W E R h C)
        (𝟙 (holomorphicOmega 1))).val.app (op U)).hom ((E.theta.val.app (op U)).hom s) :=
  congrArg (fun f : E.module ⟶ holomorphicTensor
    (holomorphicModule R.physical.bundle h C.connection) (holomorphicOmega 1) ↦
      (f.val.app (op U)).hom s) (comparisonToKernel_theta S T W E R h C H)

end MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels
