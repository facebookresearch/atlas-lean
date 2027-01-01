/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Moore

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
open scoped Simplicial

universe u

variable {k : Type u} [CommRing k] (V : SimplicialObject (ModuleCat.{u} k))

example (x : (normalizeModule V).X 0) : Moore.proj V 0 (Moore.incl V 0 x) = x :=
  Moore.proj_incl 0 x

example (x : (normalizeModule V).X (-1)) :
    Moore.incl V 0 ((normalizeModule V).d (-1) 0 x) = V.δ 0 (Moore.incl V 1 x) :=
  Moore.incl_d 0 x

example (i : ℤ) : Function.Bijective ((Moore.map (𝟙 V)).f i) :=
  ⟨Moore.map_injective _ (fun _ => Function.injective_id) i,
    Moore.map_surjective _ (fun _ => Function.surjective_id) i⟩
