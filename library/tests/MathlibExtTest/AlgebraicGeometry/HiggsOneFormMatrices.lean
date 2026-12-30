/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HiggsOneFormMatrices

set_option backward.isDefEq.respectTransparency false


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

open scoped TensorProduct

variable [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

open scoped Matrix.Norms.Elementwise

namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)} (F : Frames E r)
  (i : Fin F.count) {U V : Opens M}
variable [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  (θ : E ⟶ holomorphicTensor E (holomorphicOmega (n := n) (M := M) 1))

example (a : U ≤ F.domain i) (k j : Fin r) (x : U) (u : Coordinates n) :
    ((F.tensorCoords (holomorphicOmega 1) i a
      ((θ.val.app (op U)).hom (F.col i a k)) j).val x) ![u] =
      F.field i θ x.val u j k := by
  rw [field_apply, vec_col, Matrix.mulVec_single_one]
  rfl

example (j : Fin F.count) (x : M) (hx : x ∈ F.domain i ⊓ F.domain j) (u : Coordinates n) :
    F.field i θ x u * F.changeMatrix j i x =
      F.changeMatrix j i x * F.field j θ x u := by
  have he := (Matrix.isUnit_iff_isUnit_det _).mp (F.unit_matrix j i x hx.2 hx.1)
  rw [F.field_transition i θ j x hx, F.transition, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ he, Matrix.one_mul]

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
