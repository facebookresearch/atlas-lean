/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PGroupRankAutomorphismDerivedLengthKourovka13Problem56

/-!
# Derived length of `p`-groups with an almost regular automorphism: consequences and examples
-/

open MathlibExt.GroupTheory.PGroupRankAutomorphismDerivedLengthKourovka13Problem56Wanted

-- The bound is uniform in the prime: for given rank and number of fixed points one derived length
-- works for all primes.
example (r m : ℕ) : ∃ d : ℕ, ∀ (p : ℕ) (G : Type) [Group G] [Finite G], p.Prime → IsPGroup p G →
    SectionalRankLE G r → ∀ φ : G ≃* G, Nat.card {g : G // φ g = g} ≤ m →
      Subgroup.derivedSeries G d = ⊥ := by
  obtain ⟨f, hf⟩ := derivedLengthBoundedByRankAndFixedPoints_holds
  refine ⟨(Finset.range (m + 1)).sup (f r), fun p G _ _ hp hG hr φ hφ => ?_⟩
  refine le_bot_iff.1 (le_trans (Subgroup.derivedSeries_antitone G ?_)
    (hf p G hp hG r _ hr φ rfl).le)
  exact Finset.le_sup (f := f r) (Finset.mem_range.2 (Nat.lt_succ_of_le hφ))

-- A cyclic group has sectional rank at most one.
example (G : Type*) [Group G] [IsCyclic G] : SectionalRankLE G 1 := by
  intro H
  obtain ⟨g, hg⟩ := H.isCyclic_iff_exists_zpowers_eq.1 inferInstance
  exact ⟨{g}, by simp, by rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure, hg]⟩

-- The four-group does not have sectional rank at most one.
example : ¬ SectionalRankLE (Multiplicative (ZMod 2 × ZMod 2)) 1 := by
  intro h
  obtain ⟨S, hS, hSc⟩ := h ⊤
  obtain ⟨g, hg⟩ := Finset.card_le_one_iff_subset_singleton.1 hS
  have hle : (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) ≤ Subgroup.zpowers g := by
    rw [← hSc, Subgroup.zpowers_eq_closure]
    exact Subgroup.closure_mono (by simpa using Finset.coe_subset.2 hg)
  have hcard := Subgroup.card_le_of_le hle
  rw [Nat.card_zpowers, Subgroup.card_top, Nat.card_eq_fintype_card] at hcard
  have hord : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one two_pos
    ((by decide : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1) g)
  have hfour : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
  omega
