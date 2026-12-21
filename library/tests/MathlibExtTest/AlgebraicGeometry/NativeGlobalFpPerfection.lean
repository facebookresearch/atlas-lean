/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.NativeGlobalFpPerfection
import Batteries.Tactic.Lint

/-! # Tests for global perfection over the prime field -/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FrobeniusPerfectionModels
open MathlibExt.AlgebraicGeometry.GlobalFpPerfectionModels

variable {p : ℕ} (F : FrobeniusSource p)

-- On an affine, the comparison followed by the original ring map gives the global projection.
example (A : FpAlgebras p) :
    ((native_global_fp_perfection F).affine_comparison.app (op A)).hom.left ≫
      Spec.map ((stage F 0).app A) =
    ((native_global_fp_perfection F).projection.app (affineFp A)).left :=
  congrArg (fun f ↦ Over.Hom.left f) ((native_global_fp_perfection F).affine_projection A)

-- In particular, perfection does not introduce a point on the spectrum of the zero ring.
example (A : FpAlgebras p) [Subsingleton A] :
    IsEmpty ((native_global_fp_perfection F).functor.obj (affineFp A)).left.scheme := by
  let π : ((native_global_fp_perfection F).functor.obj (affineFp A)).left.scheme ⟶
      Spec (.of A) := ((native_global_fp_perfection F).projection.app (affineFp A)).left
  exact Function.isEmpty (β := PrimeSpectrum A) (fun x ↦ π x)

-- Perfection of a perfect scheme is isomorphic to the original scheme via its projection.
example (X : FpSchemes p) (h : IsPerfectFpScheme F X) :
    IsIso ((native_global_fp_perfection F).projection.app X) := by
  let G := native_global_fp_perfection F
  obtain ⟨s, hs⟩ := (G.universal X X h).surjective (𝟙 X)
  change s ≫ G.projection.app X = 𝟙 X at hs
  refine ⟨s, (G.universal X _ (G.perfect X)).injective ?_, hs⟩
  change (G.projection.app X ≫ s) ≫ G.projection.app X = 𝟙 _ ≫ G.projection.app X
  rw [Category.assoc, hs]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

#print axioms MathlibExt.AlgebraicGeometry.GlobalFpPerfectionModels.native_global_fp_perfection

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.NativeGlobalFpPerfection
