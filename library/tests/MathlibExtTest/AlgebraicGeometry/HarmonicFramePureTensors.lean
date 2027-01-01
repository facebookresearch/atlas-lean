/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HarmonicFramePureTensors

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry KahlerClassGeometry SmoothHarmonicBundleGeometry
open HarmonicHorizontalSheaves HarmonicHolomorphicModuleModels HolomorphicCotangentModuleModels
open HarmonicHolomorphicFrameModels HolomorphicSheafHiggsModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

example {E E' F : HolomorphicModules (n := n) (M := M)} (a : E ⟶ E')
    (U : Opens M) (e : E.val.obj (op U)) (f : F.val.obj (op U)) :
    ((tensorMap a (𝟙 F)).val.app (op U)).hom (holomorphicTensorSection E F U e f) =
      holomorphicTensorSection E' F U ((a.val.app (op U)).hom e) f :=
  tensorMap_holomorphicTensorSection a (𝟙 F) U e f

variable [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  {r : ℕ} {B : SmoothComplexBundle n M r} {h : HermitianMetric B} {A : SmoothConnection B}
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [KernelSheafCondition B h A]

-- Reconstruct an arbitrary section of the sheafified tensor, including in rank zero.
example (H : HarmonicHiggsModel B h A) (x : M) (U : Opens M) (b : U ≤ (H.frames x).domain)
    (p : ℕ) (t : (holomorphicTensor (holomorphicModule B h A)
      (holomorphicOmega p)).val.obj (op U)) :
    (∑ i : Fin r, holomorphicTensorSection (holomorphicModule B h A) (holomorphicOmega p) U
      (((H.kernelFrames x).coordinates U b).symm (Pi.single i 1))
      ((H.tensorFrames x p).coordinates U b t i)) = t := by
  apply ((H.tensorFrames x p).coordinates U b).injective
  exact (H.tensorFrames x p).coordinates_sum U b _
