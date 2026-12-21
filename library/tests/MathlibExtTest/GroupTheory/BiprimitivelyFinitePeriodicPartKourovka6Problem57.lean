/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BiprimitivelyFinitePeriodicPartKourovka6Problem57

open MathlibExt.GroupTheory.BiprimitivelyFinitePeriodicPartKourovka6Problem57Wanted

-- Extract a noncommuting pair and rule out every positive period of its product.
example : ∃ (G : Type) (_ : Group G), IsBiprimitivelyFinite G ∧
    ∃ a b : G, 0 < orderOf a ∧ 0 < orderOf b ∧ ¬ Commute a b ∧
      ∀ n : ℕ, 0 < n → (a * b) ^ n ≠ 1 := by
  by_contra h
  apply biprimitivelyFinitePeriodicPartSubgroup_refuted
  intro G inst hg a b ha hb
  by_contra hab
  exact h ⟨G, inst, hg, a, b, ha.orderOf_pos, hb.orderOf_pos,
    fun hc => hab (hc.isOfFinOrder_mul ha hb), orderOf_eq_zero_iff'.mp (orderOf_eq_zero hab)⟩
