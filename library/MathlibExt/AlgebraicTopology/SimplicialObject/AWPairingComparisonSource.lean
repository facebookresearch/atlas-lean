/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.AWPairingComparisonProperty

@[expose] public section
noncomputable section
set_option autoImplicit false
universe s u w
open CategoryTheory MonoidalCategory AlgebraicTopology

namespace AlgebraicTopology.CosimplicialCup

/-- If `m₀ = m` and `actualAWComparisonProperty` holds for `m`, then it holds for `m₀`. -/
theorem actualAWComparisonProperty_source_eq
    {A B D A' B' D' : CosimplicialObject AddCommGrpCat.{s}}
    (a : CofaceComparison A A') (b : CofaceComparison B B') (c : CofaceComparison D D')
    (m m₀ : ∀ n, A.obj (SimplexCategory.mk n) ⊗ B.obj (SimplexCategory.mk n) ⟶ D.obj (SimplexCategory.mk n))
    (m' : ∀ n, A'.obj (SimplexCategory.mk n) ⊗ B'.obj (SimplexCategory.mk n) ⟶ D'.obj (SimplexCategory.mk n))
    (hm : m₀ = m) (h : actualAWComparisonProperty a b c m m') :
    actualAWComparisonProperty a b c m₀ m' := by
  rw [hm]
  exact h

end AlgebraicTopology.CosimplicialCup
