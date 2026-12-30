/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Hitting

open MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33
open MathlibExt.GraphTheory.CayleyReturn

-- The identity is not a step, so the first two terms are both zero.
example {G : Type*} [Group G] [DecidableEq G] {k : ℕ} (Γ : RegularCayleyGraph G k) :
    ∑ i ∈ Finset.range 2, firstReturnProb Γ i = 0 := by
  rw [partial_return Γ 0, hit, avg, Finset.sum_eq_zero, zero_div]
  intro a ha
  have h : a ≠ 1 := by rintro rfl; exact Γ.one_not_mem ha
  simp [point, h]
