/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.ConeRealization

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

universe u

example {k : Type u} [CommRing k] (B : CommAlgCat.{u} k) :
    PathConnectedSpace (SSet.toTop.obj
      ((underlying k).obj (coinduced (SimplexCategory.mk 0) B))) := by
  have := contractible_coinduced (SimplexCategory.mk 0) B
  infer_instance
