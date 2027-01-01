/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HiggsPresentationFrames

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

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)}

example (F : Frames E r) (i j : Fin F.count) (U : Opens M)
    (a : U ≤ F.domain i) (b : U ≤ F.domain j) (s : E.val.obj (op U)) (x : U) :
    transitionMatrix F.bundle i j x.val *ᵥ F.vec j b s x = F.vec i a s x := by
  rw [F.transition, F.transfer j i b a]

variable [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

example (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
    (U : Opens M) (s : E.val.obj (op U)) :
    ((extensionEquiv S E _ (𝟙 ((smoothScalarExtension S).obj E))).app (op U)).hom s =
      smoothExtensionSection S E U s := by
  rw [extensionEquiv_apply]
  rfl

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
