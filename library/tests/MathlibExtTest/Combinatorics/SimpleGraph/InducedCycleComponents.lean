/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.InducedCycleComponents

/-!
# Tests for induced cycles and the components outside a closed neighborhood
-/

open SimpleGraph

-- The cycle on four vertices is an induced subgraph of itself, so the condition on the
-- components outside closed neighborhoods fails for it.
example : ¬ ∀ ⦃b a c : Fin 4⦄, (cycleGraph 4).Adj b a → (cycleGraph 4).Adj b c →
    ¬ (cycleGraph 4).Adj a c → a ≠ c →
      ∀ ⦃x y : {v | v ≠ b ∧ ¬ (cycleGraph 4).Adj b v}⦄, (cycleGraph 4).Adj a x →
        (cycleGraph 4).Adj c y →
          ¬ ((cycleGraph 4).induce {v | v ≠ b ∧ ¬ (cycleGraph 4).Adj b v}).Reachable x y := by
  rw [← forall_not_isIndContained_cycleGraph_iff]
  exact fun h => h 4 le_rfl ⟨Embedding.refl⟩

-- In the cycle on four vertices, the neighbors `1` and `3` of `0` are not adjacent and share
-- the neighbor `2` outside the closed neighborhood of `0`, which gives an induced cycle with at
-- least four vertices.
example : ∃ k, 4 ≤ k ∧ (cycleGraph k).IsIndContained (cycleGraph 4) := by
  by_contra h
  simp only [not_exists, not_and] at h
  have h2 : (2 : Fin 4) ≠ 0 ∧ ¬ (cycleGraph 4).Adj 0 2 :=
    ⟨by decide, by rw [cycleGraph_adj]; decide⟩
  have key := (forall_not_isIndContained_cycleGraph_iff (cycleGraph 4)).1 h
  exact key (b := 0) (a := 1) (c := 3) (by rw [cycleGraph_adj]; decide)
    (by rw [cycleGraph_adj]; decide) (by rw [cycleGraph_adj]; decide) (by decide)
    (x := ⟨2, h2⟩) (y := ⟨2, h2⟩) (by change (cycleGraph 4).Adj 1 2; rw [cycleGraph_adj]; decide)
    (by change (cycleGraph 4).Adj 3 2; rw [cycleGraph_adj]; decide) (Reachable.refl _)

-- In a complete graph distinct vertices are adjacent, so no induced cycle has four or more
-- vertices.
example (V : Type*) : ∀ k, 4 ≤ k → ¬ (cycleGraph k).IsIndContained (⊤ : SimpleGraph V) := by
  rw [forall_not_isIndContained_cycleGraph_iff]
  intro b a c _ _ hac hne
  exact absurd ((top_adj a c).2 hne) hac
