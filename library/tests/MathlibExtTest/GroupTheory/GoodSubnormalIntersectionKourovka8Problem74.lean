/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GoodSubnormalIntersectionKourovka8Problem74

/-!
# Tests for good subnormal subgroups

The trivial subgroup and the whole group are good subnormal subgroups. The refutation provides two
good subnormal subgroups and a subnormal subgroup whose join with their intersection is not
subnormal.
-/

open MathlibExt.GroupTheory.GoodSubnormalIntersectionKourovka8Problem74Wanted

example {G : Type*} [Group G] : IsGoodSubnormal (⊥ : Subgroup G) :=
  ⟨.bot, fun J hJ => by rwa [bot_sup_eq]⟩

example {G : Type*} [Group G] : IsGoodSubnormal (⊤ : Subgroup G) :=
  ⟨.top, fun J _ => by rw [top_sup_eq]; exact .top⟩

example : ∃ (G : Type) (_ : Group G) (H K J : Subgroup G), IsGoodSubnormal H ∧
    IsGoodSubnormal K ∧ J.IsSubnormal ∧ ¬ (H ⊓ K ⊔ J).IsSubnormal := by
  by_contra! h
  exact goodSubnormalInterGood_refuted fun G _ H K hH hK =>
    ⟨hH.1.inf hK.1, fun J hJ => h G _ H K J hH hK hJ⟩
