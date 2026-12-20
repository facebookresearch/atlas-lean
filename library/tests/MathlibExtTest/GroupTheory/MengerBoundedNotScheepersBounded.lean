/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MengerBoundedNotScheepersBounded

/-!
# Tests for the separation of Menger- and Scheepers-boundedness

Use the same sequence of neighbourhoods for the two selection properties.
-/

open MathlibExt.GroupTheory.MengerBoundedNotScheepersBoundedAMR133Problem0039Wanted
open scoped Pointwise Topology

example (ch : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G),
      TopologicalSpace.SeparableSpace G ∧ TopologicalSpace.MetrizableSpace G ∧
      ∃ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 (1 : G)) ∧
        (∃ F : ℕ → Finset G, ⋃ n, (F n : Set G) * U n = Set.univ) ∧
        ∀ F : ℕ → Finset G, ∃ E : Finset G, ∀ n, ¬ (E : Set G) ⊆ (F n : Set G) * U n := by
  obtain ⟨G, grp, top, tg, sep, met, hm, hs⟩ := chMengerBoundedNotScheepersBounded_holds ch
  simp only [IsScheepersBounded, not_forall, not_exists] at hs
  obtain ⟨U, hU, h⟩ := hs
  exact ⟨G, grp, top, tg, sep, met, U, hU, hm U hU, h⟩
