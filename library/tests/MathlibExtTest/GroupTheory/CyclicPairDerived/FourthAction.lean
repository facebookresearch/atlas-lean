/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.FourthAction

/-!
# Fourth derived actions at a point
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped IsMulCommutative

example {G : Type*} [Group G] [Finite G] (h : PairPowers G)
    (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    {g : G} (hg : g ∈ Subgroup.derivedSeries G 4) (a : Additive H) :
    (4 : ℤ) • (action H g a - a) = 0 :=
  DFunLike.congr_fun (four_diff h H hg) a
