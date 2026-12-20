/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicSubbundleComplement

/-! The restriction computes the prescribed total-space map and is unique on test schemes. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open MotivicBundleModels GeneralMotivicBundleFrameMaps
open WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (X : SmoothScheme k) (M N : X.scheme.left.Modules) (d e q : ℕ)
  (G : BundleGeometry X M d) (H : BundleGeometry X N e)
  (a : M ⟶ (Scheme.Modules.pullback (𝟙 X.scheme.left)).obj N) [Mono a]
  (hQ : AlgebraicBundleGeometry.IsBundle (cokernel a) q)

example (T : SmoothScheme k) (t : T ⟶ G.complement) (u : T ⟶ H.complement) :
    u = t ≫ (native_subbundle_complement k X M N d e q G H a hQ).map ↔
      u ≫ H.complementInclusion = t ≫ G.complementInclusion ≫ moduleSmoothMap G H (𝟙 X) a := by
  rw [(native_subbundle_complement k X M N d e q G H a hQ).square, ← Category.assoc]
  constructor
  · rintro rfl
    rfl
  · intro h
    apply Over.OverMorphism.ext
    apply (cancel_mono H.complementInclusion.left).mp
    exact congrArg (fun v : T ⟶ H.smoothTotal ↦ v.left) h
