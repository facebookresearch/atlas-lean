/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Free

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
open scoped Simplicial

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} (U : Family R)

example (x : U.val.obj (op ⦋0⦌)) : ∃ y, U.cover.val.app (op ⦋0⦌) y = x :=
  U.cover_surjective _ x

example (i : ℤ) : Function.Surjective ((Moore.map U.cover.val).f i) :=
  Moore.map_surjective _ U.cover_surjective i

example (f : (Δ[1] : SSet.{u}) ⟶ Δ[0]) (x : (Δ[1] : SSet.{u}).obj (op ⦋1⦌))
    (a : R.obj (op ⦋1⦌)) :
    (Family.freeMap R f).val.app (op ⦋1⦌) (Family.basis x a) =
      Family.basis (f.app _ x) a :=
  Family.freeMap_basis f x a
