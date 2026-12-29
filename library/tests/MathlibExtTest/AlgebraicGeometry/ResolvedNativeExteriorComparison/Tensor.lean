/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Tensor

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u
variable {k : Type u} [CommRing k] {R : SAlg k} {U V W : Family R}
    {N : ShuffleAlgebraFunctor k} (P : Coefficients N V)

example : QuasiIso (P.comparison (Family.regular R)) := by
  have := P.comparison_regular
  infer_instance

example (f : U.Hom W) (hV : V.Flat) (hf : ∀ n, Function.Injective (f.val.app n)) (i : ℤ) :
    Function.Injective ((Moore.map (f.tensor V).val).f i) :=
  Moore.map_injective _ (f.tensor_injective hV hf) i

example (n : SimplexCategoryᵒᵖ) (x : U.val.obj n) (y : V.val.obj n) :
    (Family.lift (V.tmul U).transpose).val.app n ((U.tmul V).app n x y) =
      (V.tmul U).app n y x :=
  Family.lift_tmul _ _ _
