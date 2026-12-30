/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HolomorphicHiggsRealization

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.HiggsPresentationFrames

open CategoryTheory TopologicalSpace Opposite
open KahlerClassGeometry SmoothHarmonicBundleGeometry HarmonicHolomorphicFrameModels
open HolomorphicCotangentModuleModels HolomorphicSheafHiggsModels HolomorphicSmoothScalarModels
open HiggsSmoothRealizationModels ManifoldDifferentialForms
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
  (T : TensorAssociatorSource (n := n) (M := M)) (W : CotangentWedgeSource (n := n) (M := M))
  (E : HiggsModule T W)

example : (native_holomorphic_higgs_realization S T W E).physical.bundle =
    (Frames.ofLocallyFree E.locallyFree).bundle := rfl

example :
    let R := native_holomorphic_higgs_realization S T W E
    ∀ (i : Fin R.physical.bundle.count) (U : Opens M) (a : U ≤ frameOpen R.physical.bundle i)
      (s : E.module.val.obj (op U)) (x : U) (u : Coordinates n),
      (fun j ↦ ((R.tensorCoordinates i U a 1 ((E.theta.val.app (op U)).hom s) j).val x) ![u]) =
        R.geometry.theta i x.val u *ᵥ (fun k ↦ (R.coordinates i U a s k).val x) := by
  intro R i U a s x u
  exact funext (R.theta_normalized i U a s x u)

example :
    let R := native_holomorphic_higgs_realization S T W E
    ∀ (i : Fin R.physical.bundle.count) (x : frameOpen R.physical.bundle i)
      (u v : Coordinates n), Commute (R.geometry.theta i x.val u) (R.geometry.theta i x.val v) := by
  intro R i x u v
  exact sub_eq_zero.mp (R.geometry.integrable i x.val x.property u v)

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
