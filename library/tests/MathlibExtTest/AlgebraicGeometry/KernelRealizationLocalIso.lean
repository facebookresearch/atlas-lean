/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.KernelRealizationLocalIso

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels

open CategoryTheory TopologicalSpace Opposite
open KahlerClassGeometry SmoothHarmonicBundleGeometry HarmonicHorizontalSheaves
open HarmonicReconstructionInterfaces HarmonicHolomorphicModuleModels
open HarmonicHolomorphicFrameModels HolomorphicCotangentModuleModels HolomorphicSheafHiggsModels
open HiggsSmoothRealizationModels HolomorphicSmoothScalarModels HolomorphicCoefficientSheaves
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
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
  (b : E.module ⟶ holomorphicModule R.physical.bundle h C.connection)
  (hb : ∀ (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain) (s : E.module.val.obj (op U))
    (y : U) (j : Fin E.rank),
    ((H.kernelFrames x).coordinates U a ((b.val.app (op U)).hom s) j).val y =
      (((H.frames x).gauge y.val)⁻¹ *ᵥ fun k ↦
        (R.coordinates (H.frames x).originalFrame U (a.trans (H.frames x).inFrame) s k).val y) j)

include hb in
example (U : Opens M) : Function.Bijective (b.val.app (op U)).hom := by
  have := isIso_of_kernel_coordinates S T W E R h C H b hb
  let f := (SheafOfModules.evaluation _ (op U)).map b
  exact (ConcreteCategory.isIso_iff_bijective f).mp inferInstance

end MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels
