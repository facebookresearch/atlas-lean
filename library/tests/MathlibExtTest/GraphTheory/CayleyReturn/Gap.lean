/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Gap

open MathlibExt.GraphTheory.AMR11Problem33Wanted AMR11Q33

universe u

-- The same constant works before choosing the group, including at the least allowed degree.
example : ∃ C : ℝ, C < 1 ∧ ∀ (G : Type u) [Group G] [DecidableEq G]
    (Γ : RegularCayleyGraph G 2), returnProb Γ < 1 → returnProb Γ ≤ C :=
  returnProbUniformGap_holds 2 (by decide)
