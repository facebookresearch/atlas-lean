/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.InverseHiggsKernelComparison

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

example :
    (native_inverse_higgs_kernel_comparison S T W E R h C H).iso.hom =
    comparisonToKernel S T W E R h C := rfl

example :
    (native_inverse_higgs_kernel_comparison S T W E R h C H).iso.hom ≫ H.theta =
    E.theta ≫ HolomorphicSheafHiggsModels.tensorMap
      (native_inverse_higgs_kernel_comparison S T W E R h C H).iso.hom (𝟙 _) :=
  (native_inverse_higgs_kernel_comparison S T W E R h C H).theta

example (U : Opens M) (s : holomorphicKernel R.physical.bundle h C.connection U) :
    letI := R.physical.calculus
    letI := R.physical.multiplication
    letI := R.physical.gluing
    (((native_inverse_higgs_kernel_comparison S T W E R h C H).kernelScalar.iso.hom.val.app
      (op U)).hom (smoothExtensionSection S
      (holomorphicModule R.physical.bundle h C.connection) U s)).val = s.val := by
  let := R.physical.calculus
  let := R.physical.multiplication
  let := R.physical.gluing
  exact (native_inverse_higgs_kernel_comparison S T W E R h C H).kernelScalar.normalized U s

example :
    letI := R.physical.calculus
    letI := R.physical.multiplication
    letI := R.physical.gluing
    (smoothScalarExtension S).map (comparisonToKernel S T W E R h C) ≫
      (native_inverse_higgs_kernel_comparison S T W E R h C H).kernelScalar.iso.hom =
      R.physical.comparison.hom :=
  (native_inverse_higgs_kernel_comparison S T W E R h C H).physical_normalized

end MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels
