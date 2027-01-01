/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HiggsRealizationSquare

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
namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)}
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  (F : Frames E r) (i : Fin F.count) {U : Opens M}
  (T : TensorAssociatorSource (n := n) (M := M))
  (W : CotangentWedgeSource (n := n) (M := M))
  (θ : E ⟶ holomorphicTensor E (holomorphicOmega (n := n) (M := M) 1))

example (a : U ≤ F.domain i) (x : U) (u v : Coordinates n) (k j : Fin r) :
    ((F.tensorCoords (holomorphicOmega 2) i a
      (((higgsSquare T W θ).val.app (op U)).hom (F.col i a k)) j).val x) ![u, v] =
      (F.field i θ x.val u * F.field i θ x.val v -
        F.field i θ x.val v * F.field i θ x.val u) j k := by
  rw [square_apply, vec_col, Matrix.mulVec_single_one]
  rfl

example (A : HiggsModule T W) (P : Frames A.module A.rank)
    (k : Fin P.count) (x : P.domain k) (u v : Coordinates n) :
    Commute (P.field k A.theta x.val u) (P.field k A.theta x.val v) :=
  sub_eq_zero.mp (P.field_integrable k T W A.theta A.integrable x.val x.property u v)

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
