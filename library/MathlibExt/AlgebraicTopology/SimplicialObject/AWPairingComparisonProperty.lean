/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CosimplicialCupAssociativity
public import MathlibExt.Algebra.Category.Grp.Monoidal
public import Mathlib.Algebra.Category.Grp.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
universe s u w
open CategoryTheory MonoidalCategory AlgebraicTopology

namespace AlgebraicTopology.CosimplicialCup

/-- Compatibility of the coface comparisons `a`, `b`, `c` with the Alexander–Whitney pairings of
`m` and `m'`: for all `p` and `q`, the pairing `awPair` of `m` followed by `c` in degree `p + q`
equals `a ⊗ b` followed by the pairing `awPair` of `m'`. -/
def actualAWComparisonProperty
    {A B D A' B' D' : CosimplicialObject AddCommGrpCat.{s}}
    (a : CofaceComparison A A') (b : CofaceComparison B B') (c : CofaceComparison D D')
    (m : ∀ n, A.obj (SimplexCategory.mk n) ⊗ B.obj (SimplexCategory.mk n) ⟶ D.obj (SimplexCategory.mk n))
    (m' : ∀ n, A'.obj (SimplexCategory.mk n) ⊗ B'.obj (SimplexCategory.mk n) ⟶ D'.obj (SimplexCategory.mk n)) : Prop :=
  ∀ p q, awPair A B D m p q (p + q) rfl ≫ c.app (p + q) =
    (a.app p ⊗ₘ b.app q) ≫ awPair A' B' D' m' p q (p + q) rfl

end AlgebraicTopology.CosimplicialCup
