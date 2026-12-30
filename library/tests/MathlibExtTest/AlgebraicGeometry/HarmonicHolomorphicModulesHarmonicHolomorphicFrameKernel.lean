/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModulesHarmonicHolomorphicFrameKernel

/-!
# Tests for holomorphic frame coordinates

Fix a smooth complex bundle with a Hermitian metric and a smooth connection on a manifold smooth
over both `ℝ` and `ℂ`. Assume section calculus for the unitary part of the connection and the
bar multiplication rule. For a supplied local holomorphic frame and an open set inside its domain,
the tests recover the original smooth coordinates from any holomorphic tuple and check that
restricting a kernel section restricts each of its holomorphic coordinates.
-/

noncomputable section

open TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open MathlibExt.AlgebraicGeometry.HolomorphicCoefficientSheaves
open scoped Manifold ContDiff Matrix

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  (x : M) (F : LocalHolomorphicFrame B h A x) (U : Opens M) (a : U ≤ F.domain)

private abbrev model := harmonic_holomorphic_frame_kernel B h A x F

example (f : Fin r → HolomorphicScalars (n := n) U) (y : U) :
    coordinateSection B F.originalFrame U (((model B h A x F).coordinates U a).symm f).val y.val =
      F.gauge y.val *ᵥ (fun j ↦ (f j).val y) := by
  let C := model B h A x F
  let s := (C.coordinates U a).symm f
  have hcoord : (fun j ↦ (f j).val y) =
      (F.gauge y.val)⁻¹ *ᵥ coordinateSection B F.originalFrame U s.val y.val := by
    funext j
    simpa only [s, LinearEquiv.apply_symm_apply] using C.formula U a s y j
  rw [hcoord, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((F.gauge y.val).isUnit_iff_isUnit_det.mp (F.invertible ⟨y.val, a y.property⟩)),
    Matrix.one_mulVec]

example (V : Opens M) (c : V ≤ U) (s : holomorphicKernel B h A U) (j : Fin r) :
    (model B h A x F).coordinates V (c.trans a) (holomorphicRestriction B h A c s) j =
      restriction (Coordinates n) M c ((model B h A x F).coordinates U a s j) := by
  apply Subtype.ext
  funext y
  exact (model B h A x F).restriction U V a (c.trans a) c s y j
