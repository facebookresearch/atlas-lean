/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.SelfCentralizing

/-!
# A normal abelian subgroup containing the center
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped IsMulCommutative

example {G : Type} [Group G] [Finite G] (h : PairPowers G) :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧
      Subgroup.center G ≤ A := by
  obtain ⟨A, hn, ha, he⟩ := self_centralizing h
  exact ⟨A, hn, ha, (Subgroup.center_le_centralizer A).trans he.le⟩
