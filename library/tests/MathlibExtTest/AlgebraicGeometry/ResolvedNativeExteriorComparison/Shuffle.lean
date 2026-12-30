/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Shuffle

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
open MathlibExt.CategoryTheory.DGBarDiagonalModels (tensorElement)
open MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence (tensor_braid)

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W : Family R}
    (b : Pairing U V W) (N : ShuffleAlgebraFunctor k)

example (x : (normalizeModule U.val).X (-1)) (y : (normalizeModule V.val).X (-1)) :
    (b.transpose.shuffle N).f (-2) (tensorElement _ _ (by decide) y x) =
      ((-1 : ℤ) * (-1)).negOnePow •
        (b.shuffle N).f (-2) (tensorElement _ _ (by decide) x y) := by
  rw [b.shuffle_transpose, HomologicalComplex.comp_f, ModuleCat.comp_apply, tensor_braid,
    map_zsmul_unit]

example (x : (normalizeModule U.val).X (-1)) (y : (normalizeModule V.val).X 0)
    (a : (normalizeModule (Family.regular R).val).X (-1)) :
    (b.shuffle N).f (-2) (tensorElement _ _ (by decide)
      ((U.left.transpose.shuffle N).f (-2) (tensorElement _ _ (by decide) x a)) y) =
    (b.shuffle N).f (-2) (tensorElement _ _ (by decide) x
      ((V.left.shuffle N).f (-1) (tensorElement _ _ (by decide) a y))) :=
  b.shuffle_balance N (by decide : (-1 : ℤ) + -1 = -2) (add_zero _) (add_zero _) x a y

example (x : (normalizeModule U.val).X (-1)) (y : (normalizeModule V.val).X 0)
    (a : (normalizeModule (Family.regular R).val).X (-1)) :
    (W.left.transpose.shuffle N).f (-2) (tensorElement _ _ (by decide)
      ((b.shuffle N).f (-1) (tensorElement _ _ (by decide) x y)) a) =
    (b.shuffle N).f (-2) (tensorElement _ _ (by decide) x
      ((V.left.transpose.shuffle N).f (-1) (tensorElement _ _ (by decide) y a))) :=
  b.shuffle_right N (add_zero _) (zero_add _) (by decide : (-1 : ℤ) + -1 = -2) x y a
