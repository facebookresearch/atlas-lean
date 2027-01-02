/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Growth

open MathlibExt.GraphTheory.CayleyReturn MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33

example {G : Type*} [Group G] [DecidableEq G] {k : ℕ} (Γ : RegularCayleyGraph G k)
    (hk : 0 < k) (hq : Quadratic (alphabet Γ)) : 1 ≤ returnProb Γ :=
  le_of_not_gt fun hr ↦ not_quadratic Γ hk hr hq
