/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HorizontalStalkEvaluation

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.FlatBundleMonodromyModels
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M]
  {n : ℕ} [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HasSheafify (Opens.grothendieckTopology M) (ModuleCat.{0} ℂ)]

example {r : ℕ} (B : SmoothComplexBundle n M r) (A : SmoothConnection B)
    [SectionCalculus B A.value] (hA : IsFlat B A) (x : M) (U : Opens M)
    (hx : x ∈ U) (s : horizontalModule B A.value U) :
    (native_flat_horizontal_stalk_realization n r B A hA x).iso
      ((TopCat.Presheaf.germ (X := TopCat.of M) (horizontalSheaf B A.value).obj U x hx).hom
        (horizontalSheafSection B A U s)) = s.val ⟨x, hx⟩ :=
  (native_flat_horizontal_stalk_realization n r B A hA x).normalized U hx s

example (B : SmoothComplexBundle n M 0) (A : SmoothConnection B)
    [SectionCalculus B A.value] (hA : IsFlat B A) (x : M)
    (v : coefficientStalk (horizontalSheaf B A.value) x) : v = 0 := by
  apply (native_flat_horizontal_stalk_realization n 0 B A hA x).iso.injective
  exact Subsingleton.elim (α := FiberCoordinates 0) _ _
