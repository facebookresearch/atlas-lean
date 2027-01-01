/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicTensorFrame

/-!
# Tests for tensor coordinates in a holomorphic frame

A tuple supported at one index corresponds to the tensor of the matching frame section
with its component form.
-/

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {r : ℕ}
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [MathlibExt.AlgebraicGeometry.HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [KernelSheafCondition B h A]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
example (x : M) (F : LocalHolomorphicFrame B h A x) (C : KernelFrameModel B h A F)
    (p : ℕ) (U : Opens M) (a : U ≤ F.domain) (i : Fin r)
    (α : holomorphicFormModule (n := n) U p) :
    ((harmonic_holomorphic_tensor_frame B h A x F C p).coordinates U a).symm (Pi.single i α) =
      holomorphicTensorSection (holomorphicModule B h A) (holomorphicOmega (n := n) p) U
        ((C.coordinates U a).symm (Pi.single i 1)) α := by
  rw [LinearEquiv.symm_apply_eq]
  funext j
  rw [TensorFrameModel.formula, LinearEquiv.apply_symm_apply]
  by_cases hji : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same]
    apply Subtype.ext
    funext y
    exact (one_smul ℂ (α.val y)).symm
  · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji]
    apply Subtype.ext
    funext y
    exact (zero_smul ℂ (α.val y)).symm
