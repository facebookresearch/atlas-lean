/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SchurMultiplierRankPGroupKourovka4Problem67
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for the rank of the Schur multiplier of a finite p-group

* The bound applies to a family with groups of unbounded order for every prime: one number bounds
  the generators of the Schur multipliers of all finite cyclic `p`-groups, for all primes `p`.
* The trivial group has rank at most `0`, so the case `r = 0` of the statement is not empty.
* The bound can be taken monotone in the rank.
-/

open MathlibExt.GroupTheory.SchurMultiplierRankPGroupKourovka4Problem67Wanted
open MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58Wanted (RankLE)

private lemma rankLE_one_of_isCyclic (G : Type) [Group G] [IsCyclic G] : RankLE G 1 := by
  intro H _
  obtain ⟨g, hg⟩ := H.isCyclic_iff_exists_zpowers_eq.mp inferInstance
  exact ⟨{g}, by simp, by simpa [Subgroup.zpowers_eq_closure] using hg⟩

example : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [IsCyclic G],
    IsPGroup p G → ∃ s : Finset (schurMultiplier G), s.card ≤ N ∧
      Submodule.span ℤ (s : Set (schurMultiplier G)) = ⊤ := by
  obtain ⟨f, hf⟩ := schurMultiplierRankBounded_holds
  exact ⟨f 1, fun p _ G _ _ _ hG => hf p G hG 1 (rankLE_one_of_isCyclic G)⟩

example (G : Type) [Group G] [Subsingleton G] : RankLE G 0 := fun H _ =>
  ⟨∅, by simp, by simp [Subsingleton.elim H ⊥]⟩

example : ∃ f : ℕ → ℕ, Monotone f ∧ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G],
    IsPGroup p G → ∀ r : ℕ, RankLE G r → ∃ s : Finset (schurMultiplier G), s.card ≤ f r ∧
      Submodule.span ℤ (s : Set (schurMultiplier G)) = ⊤ := by
  obtain ⟨f, hf⟩ := schurMultiplierRankBounded_holds
  refine ⟨fun r => ∑ i ∈ Finset.range (r + 1), f i, fun a b hab =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab)), ?_⟩
  intro p _ G _ _ hG r hr
  obtain ⟨s, hs, hspan⟩ := hf p G hG r hr
  exact ⟨s, hs.trans (Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
    (Finset.self_mem_range_succ r)), hspan⟩
