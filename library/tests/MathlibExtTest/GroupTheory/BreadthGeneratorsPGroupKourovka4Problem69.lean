/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BreadthGeneratorsPGroupKourovka4Problem69

/-!
# Tests for generation by large-breadth elements

At threshold two, if the derived subgroup has more than `p` elements, every proper subgroup
misses an element of breadth at least two. At threshold zero the generating set is the whole group.
-/

open MathlibExt.GroupTheory.BreadthGeneratorsPGroupKourovka4Problem69Wanted

example (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (h : p < Nat.card (commutator G)) (M : Subgroup G) (hM : M ≠ ⊤) :
    ∃ x : G, x ∉ M ∧ 2 ≤ ClassBreadth.elementBreadth p x := by
  have ht := generatedByElementsOfLargeBreadth_holds p G hG 2 (by simpa using h)
  by_contra! hn
  apply hM
  apply top_unique
  rw [← ht, Subgroup.closure_le]
  intro x hx
  exact by_contra fun ho => (hn x ho).not_ge hx

example (p : ℕ) (G : Type) [Group G] [Finite G] :
    Subgroup.closure {x : G | 0 ≤ ClassBreadth.elementBreadth p x} = ⊤ := by simp
