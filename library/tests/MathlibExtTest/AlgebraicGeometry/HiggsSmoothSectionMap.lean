/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HiggsSmoothSectionMap

namespace MathlibExt.AlgebraicGeometry.HiggsPresentationFrames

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

namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)} (F : Frames E r)
  {U V : Opens M} (i : Fin F.count)

example (s : E.val.obj (op U)) (x : U) (hi : x.val ∈ F.domain i) :
    coordinateSection F.bundle i U (F.raw U s) x.val = F.value i s x hi :=
  F.coordinate_raw i s x hi

variable [SectionCalculus F.bundle 0] [SmoothSectionMultiplication F.bundle]
  [SmoothBundleSheafCondition F.bundle]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (S : HolomorphicSmoothInclusionSource (n := n) (M := M))

example (a : U ≤ F.domain i) (k : Fin r) (x : U) :
    coordinateSection F.bundle i U
      (((F.forward S).val.app (op U)).hom
        (smoothExtensionSection S E U (F.col i a k))).val x.val = Pi.single k 1 := by
  rw [F.coordinate_unit i S a, F.vec_col]

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
