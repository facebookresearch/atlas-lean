/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.Solvability

/-!
# Solvability after passing to a quotient
-/

open MathlibExt.GroupTheory.CyclicPairDerived

example {G : Type} [Group G] [Finite G]
    (h : ∀ x y : G, IsCyclic (⁅Subgroup.closure {x, y}, Subgroup.closure {x, y}⁆ :
      Subgroup G)) (N : Subgroup G) [N.Normal] : Group.IsSolvable (G ⧸ N) :=
  ((pairPowers_of_cyclic h).quotient N).solvable
