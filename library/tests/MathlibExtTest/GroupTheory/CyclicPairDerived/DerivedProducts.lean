/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.DerivedProducts

/-!
# Consequences for actions on the fourth derived subgroup
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped commutatorElement

example {G R : Type} [Group G] [Ring R] {ρ : G →* R} (h : Reduced ρ)
    {x y : G} (hx : x ∈ Subgroup.derivedSeries G 3)
    (hy : y ∈ Subgroup.derivedSeries G 3) : ρ ⁅x, y⁆ = 1 :=
  h.fourth (by rw [show 4 = 3 + 1 from rfl, Subgroup.derivedSeries_succ]
               exact Subgroup.commutator_mem_commutator hx hy)
