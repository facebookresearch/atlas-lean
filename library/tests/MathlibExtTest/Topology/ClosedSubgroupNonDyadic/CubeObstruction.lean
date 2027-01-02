/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ClosedSubgroupNonDyadic.CubeObstruction

/-! # Tests for the obstruction to encoding colorings -/

open Cardinal Set ClosedSubgroupNonDyadic

/-- The obstruction also applies to disjoint tests, with no exceptional collisions. -/
example {κ A J : Type} [Uncountable A] (h : #A < #J)
    (E : J → A → Set (κ → Bool)) (ho : ∀ j a, IsClopen (E j a))
    (hd : ∀ j, Pairwise (Function.onFun Disjoint (E j))) :
    ¬ ∀ c : J → A, ∃ x, ∀ j, x ∈ E j (c j) := by
  classical
  intro hr
  refine no_cube_coloring h (fun a b => if a = b then univ else ∅) E ?_ ho ?_ ?_
  · intro a b
    split
    · exact isClopen_univ
    · exact isClopen_empty
  · intro x j a b ha hb
    split
    · exact mem_univ _
    · rename_i hne
      exact (Set.disjoint_left.mp (hd j hne) ha hb).elim
  · intro c
    obtain ⟨x, hx⟩ := hr c
    exact ⟨x, by simp, hx⟩
