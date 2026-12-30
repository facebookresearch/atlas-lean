/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.SmallestPrime

/-!
# Products of elements of odd order
-/

open MathlibExt.GroupTheory.CyclicPairDerived

example {G : Type} [Group G] [Finite G] (h : PairPowers G) (he : (Nat.card G).minFac = 2)
    {x y : G} (hx : Nat.Coprime 2 (orderOf x)) (hy : Nat.Coprime 2 (orderOf y)) :
    Nat.Coprime 2 (orderOf (x * y)) :=
  coprime_mul h he.symm hx hy
