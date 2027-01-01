/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.FifthAction

/-!
# Applied conjugation bounds
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped IsMulCommutative commutatorElement

variable {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    (h : PairPowers G)

include h in
example (x y : G) (a : Additive H) (ha : (2 : ℤ) • a = 0) :
    action H ⁅x, y⁆ a = a :=
  Quadratic.fixes_two (action_scalar h H) ⟨x, y, rfl⟩ ha

include h in
example {x : G} (hx : x ∈ Subgroup.derivedSeries G 5) (a : Additive H) :
    action H x a = a := by rw [fifth_action H h hx]; rfl
