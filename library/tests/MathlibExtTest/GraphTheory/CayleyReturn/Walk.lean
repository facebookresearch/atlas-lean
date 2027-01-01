/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Walk

open MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33

example {G : Type*} [Group G] [DecidableEq G] {k : ℕ} (Γ : RegularCayleyGraph G k) :
    firstReturnProb Γ 0 = 0 := by simp [firstReturnProb]
