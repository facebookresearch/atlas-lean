/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialSectionLifting.Evaluation

open CategoryTheory MonoidalCategory SSet
open MathlibExt.AlgebraicTopology CategoricalCocartesianSections InitialSectionLifting
open scoped Simplicial

universe u

example {E A B : SSet.{u}} {p : E ⟶ B} {q : A ⟶ B} (s : Δ[1] ⟶ sectionsOver p q) :
    pack (unpack s) (unpack_over s) (unpack_horizontal s) = s := by
  apply unpack_injective
  rw [unpack_pack]
