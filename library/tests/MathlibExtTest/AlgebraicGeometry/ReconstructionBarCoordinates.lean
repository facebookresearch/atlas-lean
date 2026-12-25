/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ReconstructionBarCoordinates

namespace MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces

open KahlerClassGeometry SmoothHarmonicBundleGeometry
open HarmonicHorizontalSheaves HarmonicHolomorphicModuleModels
open HarmonicHolomorphicSectionKernels HolomorphicCoefficientSheaves ManifoldDifferentialForms
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology ComplexOrder

set_option backward.isDefEq.respectTransparency false

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
variable (B : SmoothComplexBundle n M r) (h : HermitianMetric B)
variable (F : HolomorphicHiggsField B)
  (C : ConnectionRealization B (reconstructedConnection B h F.value))

example (i : Fin B.count) (x : M) (hx : x ∈ B.core.baseSet i) :
    extractedTheta B h C.connection i x = F.value B i x := by
  funext u
  exact (reconstruction_components B h F C i x hx u).2

example (U : TopologicalSpace.Opens M) (s : RoughSection B U) (hs : IsSmoothSection B U s)
    (hf : ∀ (i : Fin B.count) (j : Fin r), IsHolomorphic (Coordinates n) M
      (fun y : ↥(U ⊓ frameOpen B i) ↦ coordinateSection B i U s y.val j))
    (i : Fin B.count) (x : U) (hx : x.val ∈ B.core.baseSet i) (u : Coordinates n) :
    barConnectionValue B h C.connection i U s x u = 0 :=
  (barHolomorphic_of_coordinates B h F C U s hs hf).2 i x hx u

end MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
