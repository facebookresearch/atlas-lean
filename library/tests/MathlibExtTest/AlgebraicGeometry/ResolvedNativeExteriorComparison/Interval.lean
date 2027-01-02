/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Interval

open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Interval

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V : Family R} {p : U.Hom V} {s : V.Hom U}

example : (normalizeModule (line R).val).d (-1) 0 (edge R) = endpoint R 1 - endpoint R 0 :=
  edge_d R

example (H : Contraction p s) (N : ShuffleAlgebraFunctor k) (x : (normalizeModule U.val).X 0) :
    (normalizeModule U.val).d (-1) 0 (H.hom N (by decide) x) =
      x - (Moore.map s.val).f 0 ((Moore.map p.val).f 0 x) := by
  have he := H.hom_d N (by decide : (-1 : ℤ) + 1 = 0) x
  rw [Moore.pos (by decide : (0 : ℤ) < 0 + 1) ((normalizeModule U.val).d 0 (0+1) x),
    map_zero, add_zero] at he
  exact he
