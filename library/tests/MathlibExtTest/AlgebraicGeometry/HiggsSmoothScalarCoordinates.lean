/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HiggsSmoothScalarCoordinates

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
variable [SectionCalculus F.bundle 0] [SmoothSectionMultiplication F.bundle]
  [SmoothBundleSheafCondition F.bundle]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (S : HolomorphicSmoothInclusionSource (n := n) (M := M))

example (U : Opens M) (s : E.val.obj (op U)) :
    ((F.comparison S).inv.val.app (op U)).hom
      (⟨F.raw U s, F.raw_smooth U s⟩ : smoothSectionModule F.bundle U) =
        smoothExtensionSection S E U s := by
  rw [← F.forward_unit S U s, ← F.comparison_hom S]
  exact congrArg (fun f : (smoothScalarExtension S).obj E ⟶ (smoothScalarExtension S).obj E ↦
    (f.val.app (op U)).hom (smoothExtensionSection S E U s)) (F.comparison S).hom_inv_id

example (U : Opens M) (s : smoothSectionModule F.bundle U) :
    ((F.comparison S).hom.val.app (op U)).hom (((F.comparison S).inv.val.app (op U)).hom s) = s :=
  congrArg (fun f : smoothBundleModule F.bundle ⟶ smoothBundleModule F.bundle ↦
    (f.val.app (op U)).hom s) (F.comparison S).inv_hom_id

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
