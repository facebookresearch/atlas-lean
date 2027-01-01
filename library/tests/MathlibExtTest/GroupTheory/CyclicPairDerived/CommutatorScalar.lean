/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.CommutatorScalar

/-!
# Square of a commutator difference on an element
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped commutatorElement IsMulCommutative

example {G : Type} [Group G] [Finite G] (h : PairPowers G)
    (H : Subgroup G) [H.Normal] [IsMulCommutative H] (x y : G) (a : Additive H) :
    let d := action H ⁅x, y⁆ - 1
    d (d a) + d (d a) = 0 := by
  have he := twice_square H h x y
  dsimp only at he
  let d := action H ⁅x, y⁆ - 1
  have h₁ := (two_smul ℤ (d * d)).symm.trans he
  exact DFunLike.congr_fun h₁ a
