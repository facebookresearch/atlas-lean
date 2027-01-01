/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Relative

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W : Family R}
    {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)

example (b : Pairing U V W) (x : (normalizeModule U.val).X (-1))
    (y : (value _ _ P.M.obj).X 0) :
    (P.relative b).lift.f (-1) (Balanced.pair (U.right N) P.L.map (add_zero _) x y) =
      (b.shuffle N).f (-1) (tensorElement _ _ (add_zero _) x (P.e.hom.f 0 y)) :=
  P.relative_pair b _ _ _

example (f : U.Hom W) (hf : ∀ n, Function.Surjective (f.val.app n)) (t : ℤ) :
    Function.Surjective ((P.map f).f t) :=
  Balanced.mapLeft_surjective P.L P.M.property (W.right_assoc N) _ (f.right_linear N)
    (Moore.map_surjective f.val hf) t
