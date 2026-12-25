/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HarmonicKernelHiggsAdapter

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry KahlerClassGeometry SmoothHarmonicBundleGeometry
open HarmonicHorizontalSheaves HarmonicHolomorphicModuleModels HolomorphicCotangentModuleModels
open HarmonicHolomorphicFrameModels HolomorphicSheafHiggsModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  {r : ℕ} (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [KernelSheafCondition B h A] (T : TensorAssociatorSource (n := n) (M := M))
  (W : CotangentWedgeSource (n := n) (M := M)) (hh : IsPluriharmonic B h A)
  (H : HarmonicHiggsModel B h A)

-- The square itself satisfies the frame formula even before invoking pluriharmonicity.
noncomputable example : HiggsExteriorSquare B h A H :=
  ⟨higgsSquare T W H.theta, H.higgsSquare_formula T W⟩

example : (native_harmonic_kernel_higgs_adapter B h A T W hh H).object.module =
    holomorphicModule B h A := rfl

example : (native_harmonic_kernel_higgs_adapter B h A T W hh H).object.rank = r := rfl

example : (native_harmonic_kernel_higgs_adapter B h A T W hh H).object.theta = H.theta := rfl

example : IsLocallyFreeRank (holomorphicModule B h A) r :=
  (native_harmonic_kernel_higgs_adapter B h A T W hh H).object.locallyFree

example : higgsSquare T W H.theta = 0 :=
  (native_harmonic_kernel_higgs_adapter B h A T W hh H).object.integrable
