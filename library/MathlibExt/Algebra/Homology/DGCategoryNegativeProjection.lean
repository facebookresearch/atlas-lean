/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryTraceModels
public import MathlibExt.Algebra.Homology.WeightedClosedFormSpaces

/-!
# The negative-cyclic projection of a DG category

The completed negative-cyclic model `N` of the mixed trace `M` of a DG category has, in each
degree, the product of the trace terms indexed by the powers of `u`. Its forgetful map to the
Hochschild trace keeps the `u^0` coefficient. This file provides it as the wanted definition
`dg_category_negative_projection`, keeping its full name (hence `nolint defsWithUnderscore` on
it). The map is the projection `weightProjection` of `WeightedClosedFormSpaces` onto the
coefficient of index `0`, a cochain map by `differential_first` there; that coefficient
projection is `coefficientZero` by definition.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.WeightedClosedFormSpaces

universe u

/-- The source forgetful cochain map is the fixed u^0 coefficient projection. -/
@[nolint defsWithUnderscore]
def dg_category_negative_projection (k : Type u) [Field k] (C : DGCat k)
    (M : TraceMixedModel C) (N : NegativeTraceModel M) : NegativeProjectionModel N where
  map := weightProjection N
  normalized _ := rfl

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
