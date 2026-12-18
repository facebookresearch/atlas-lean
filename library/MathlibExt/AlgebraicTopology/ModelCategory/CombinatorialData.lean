/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the ATLAS development in PR #6275:
https://github.com/facebookresearch/atlas-lean/blob/cf9dc0e690eabebfa763b01cf3492e08ef822c88/MathlibExt/AlgebraicTopology/ModelCategory/Combinatorial.lean#L44-L53
The linked source has the same Meta copyright and ATLAS license as this file.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Original fixed-cardinal combinatorial data

This predicate retains the original common regular cardinal, local
presentability and complete generation datum. No witness or model is installed.
-/

@[expose] public section

universe w v u

open CategoryTheory

namespace HomotopicalAlgebra

/-- A model category is combinatorial in universe `w` if some regular `κ : Cardinal.{w}`
with a bottom on `κ.ord.ToType` witnesses both `IsCardinalLocallyPresentable C κ` and
`Nonempty (CofibrantGenerationData C κ)`. -/
@[pp_with_univ]
class IsCombinatorialModelCategory
    (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  exists_cardinal :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular)
      (_ : OrderBot κ.ord.ToType),
      IsCardinalLocallyPresentable C κ ∧
        Nonempty (CofibrantGenerationData C κ)

end HomotopicalAlgebra
