/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicPullbackComplement

/-! The restriction on nonzero vectors lies over the original base morphism. -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open MotivicBundleModels GeneralMotivicBundleFrameMaps
open WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

example {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
    (X Y : SmoothScheme k) (f : X ⟶ Y) (M : Y.scheme.left.Modules) (d : ℕ)
    (G : BundleGeometry Y M d)
    (H : BundleGeometry X ((Scheme.Modules.pullback f.left).obj M) d) :
    (native_pullback_complement k X Y f M d G H).map ≫ G.complementInclusion ≫ G.projection =
      H.complementInclusion ≫ H.projection ≫ f := by
  rw [← Category.assoc, ← (native_pullback_complement k X Y f M d G H).square, Category.assoc]
  apply congrArg (H.complementInclusion ≫ ·)
  apply Over.OverMorphism.ext
  change (moduleSmoothMap H G f (𝟙 _)).left ≫ G.projection.left = H.projection.left ≫ f.left
  simp [moduleSmoothMap, BundleGeometry.projection, moduleTotalMap_over]
