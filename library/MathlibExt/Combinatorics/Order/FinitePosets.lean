/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Lattice.Nat

/-!
# Mirsky's theorem

In a finite poset the maximum size of a chain equals the minimum number of antichains covering
it.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Order.FinitePosets

-- Finite antichain covers.

/-- **Finite antichain covers.** Let $\alpha$ be a partially ordered set. A finite family $C$ of
finite subsets of $\alpha$ is a finite antichain cover of $\alpha$ when every member of $C$ is an
antichain and every element of $\alpha$ belongs to some member of $C$. -/
def IsAntichainCoverFin {α : Type*} [PartialOrder α] (C : Finset (Finset α)) : Prop :=
  (∀ s ∈ C, IsAntichain (· ≤ ·) (s : Set α)) ∧ ∀ a : α, ∃ s ∈ C, a ∈ s

-- Natural-number invariants via sup/inf over powersets (avoids heavy `Fintype (Finset α)`).

open Classical in
/-- **Maximum chain size.** For a finite partially ordered set $\alpha$, the maximum chain size of
$\alpha$ is the largest cardinality of a chain in $\alpha$, that is, of a set of pairwise
comparable elements. -/
noncomputable def maxChainSize
    (α : Type*) [Fintype α] [PartialOrder α] : ℕ :=
  ((Finset.univ : Finset α).powerset).sup fun s =>
    if IsChain (· ≤ ·) (s : Set α) then s.card else 0

open Classical in
/-- **Minimum antichain cover size.** For a finite partially ordered set $\alpha$, the minimum
antichain cover size of $\alpha$ is the smallest number of antichains in $\alpha$ whose union is
all of $\alpha$. -/
noncomputable def minAntichainCoverSize
    (α : Type*) [Fintype α] [PartialOrder α] : ℕ :=
  let all : Finset (Finset (Finset α)) := (Finset.univ.powerset).powerset
  let valid := all.filter fun C => IsAntichainCoverFin (α := α) C
  if h : valid.Nonempty then valid.inf' h fun C => C.card else 0

theorem isAntichainCoverFin_iff {α : Type*} [PartialOrder α] (C : Finset (Finset α)) :
    IsAntichainCoverFin C ↔ (∀ s ∈ C, IsAntichain (· ≤ ·) (s : Set α)) ∧ ∀ a : α, ∃ s ∈ C, a ∈ s :=
  Iff.rfl

private theorem singletons_isAntichainCover {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] : IsAntichainCoverFin (α := α)
      ((Finset.univ : Finset α).image fun a => ({a} : Finset α)) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ht
    show IsAntichain (· ≤ ·) ((({a} : Finset α)) : Set α)
    rw [Finset.coe_singleton]
    exact IsAntichain.singleton
  · intro a
    exact ⟨{a}, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩,
      Finset.mem_singleton_self a⟩

private theorem chain_card_le_cover {α : Type*} [PartialOrder α] (s : Finset α)
    (C : Finset (Finset α))
    (hs : IsChain (· ≤ ·) (s : Set α))
    (hC : IsAntichainCoverFin (α := α) C) : s.card ≤ C.card := by
  choose f hfC hf using hC.2
  exact Finset.card_le_card_of_injOn f (fun x _ => hfC x) fun x hx y hy hxy =>
    inter_subsingleton_of_isChain_of_isAntichain hs (hC.1 _ (hfC x)) ⟨hx, hf x⟩ ⟨hy, hxy ▸ hf y⟩

theorem card_le_maxChainSize {α : Type*} [Fintype α] [PartialOrder α]
    (s : Finset α) (hs : IsChain (· ≤ ·) (s : Set α)) : s.card ≤ maxChainSize α := by
  classical
  have hle : (if IsChain (· ≤ ·) (s : Set α) then s.card else 0) ≤ maxChainSize α :=
    Finset.le_sup (f := fun (t : Finset α) => if IsChain (· ≤ ·) (t : Set α) then t.card else 0)
      (Finset.mem_powerset.mpr (Finset.subset_univ s))
  rwa [ite_eq_left hs] at hle

theorem exists_chain_card_eq_maxChainSize {α : Type*} [Fintype α]
    [PartialOrder α] : ∃ s : Finset α, IsChain (· ≤ ·) (s : Set α) ∧ s.card = maxChainSize α := by
  classical
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup ((Finset.univ : Finset α).powerset)
    (Finset.powerset_nonempty _) (fun t => if IsChain (· ≤ ·) (t : Set α) then t.card else 0)
  have h2 : (if IsChain (· ≤ ·) (s : Set α) then s.card else 0) = maxChainSize α := hs.symm
  by_cases hc : IsChain (· ≤ ·) (s : Set α)
  · rw [ite_eq_left hc] at h2
    exact ⟨s, hc, h2⟩
  · rw [ite_eq_right hc] at h2
    refine ⟨∅, ?_, by rw [Finset.card_empty, h2]⟩
    rw [Finset.coe_empty]
    exact IsChain.empty

theorem minAntichainCoverSize_le_card {α : Type*} [Fintype α] [PartialOrder α]
    (C : Finset (Finset α)) (hC : IsAntichainCoverFin C) : minAntichainCoverSize α ≤ C.card := by
  classical
  have hCmem : C ∈ ((((Finset.univ.powerset).powerset :
      Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun t _ =>
      Finset.mem_powerset.mpr (Finset.subset_univ t), hC⟩
  have hne : ((((Finset.univ.powerset).powerset :
      Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C).Nonempty :=
    ⟨C, hCmem⟩
  have heq : minAntichainCoverSize α = ((((Finset.univ.powerset).powerset :
      Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C).inf'
      hne (fun C => C.card) := dite_eq_left hne
  rw [heq]
  exact Finset.inf'_le _ hCmem

theorem exists_antichainCover_card_eq_minAntichainCoverSize {α : Type*} [Fintype α]
    [PartialOrder α] :
    ∃ C : Finset (Finset α), IsAntichainCoverFin C ∧ C.card = minAntichainCoverSize α := by
  classical
  have hC₀mem : ((Finset.univ : Finset α).image fun a => ({a} : Finset α)) ∈
      ((((Finset.univ.powerset).powerset : Finset (Finset (Finset α)))).filter
        fun C => IsAntichainCoverFin (α := α) C) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun t _ =>
      Finset.mem_powerset.mpr (Finset.subset_univ t), singletons_isAntichainCover (α := α)⟩
  have hne : ((((Finset.univ.powerset).powerset : Finset (Finset (Finset α)))).filter
      fun C => IsAntichainCoverFin (α := α) C).Nonempty := ⟨_, hC₀mem⟩
  obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_inf' hne (fun C => C.card)
  have heq : minAntichainCoverSize α = ((((Finset.univ.powerset).powerset :
      Finset (Finset (Finset α)))).filter fun C => IsAntichainCoverFin (α := α) C).inf'
      hne (fun C => C.card) := dite_eq_left hne
  exact ⟨C, (Finset.mem_filter.mp hC).2, by rw [heq, hCeq]⟩

-- Helpers for Mirsky's theorem: rank each element by the longest chain strictly below it.

open Classical in
private noncomputable def chainHeightOf {α : Type*} [Fintype α] [PartialOrder α] (a : α) : ℕ :=
  ((Finset.univ : Finset α).powerset.filter fun s : Finset α =>
    IsChain (· ≤ ·) (s : Set α) ∧ ∀ b ∈ s, b < a).sup Finset.card

private theorem exists_chain_card_eq_chainHeightOf_add_one {α : Type*} [Fintype α]
    [PartialOrder α] (a : α) : ∃ s : Finset α, IsChain (· ≤ ·) (s : Set α) ∧
      (∀ b ∈ s, b ≤ a) ∧ s.card = chainHeightOf a + 1 := by
  classical
  obtain ⟨s, hs, hcard⟩ := Finset.exists_mem_eq_sup
    ((Finset.univ : Finset α).powerset.filter fun s : Finset α =>
      IsChain (· ≤ ·) (s : Set α) ∧ ∀ b ∈ s, b < a) ⟨∅, by simp⟩ Finset.card
  obtain ⟨-, hs, hlt⟩ := Finset.mem_filter.mp hs
  refine ⟨insert a s, ?_, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hs.insert fun b hb _ => Or.inr (hlt b hb).le
  · simpa using fun b hb => (hlt b hb).le
  · rw [Finset.card_insert_of_notMem fun h => (hlt a h).false, chainHeightOf, hcard]

private theorem chainHeightOf_lt {α : Type*} [Fintype α] [PartialOrder α] {a b : α}
    (hab : a < b) : chainHeightOf a < chainHeightOf b := by
  classical
  obtain ⟨s, hs, hle, hcard⟩ := exists_chain_card_eq_chainHeightOf_add_one a
  rw [← Nat.add_one_le_iff, ← hcard]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr s.subset_univ, hs, fun c hc => (hle c hc).trans_lt hab⟩)

/-- **Dual of Dilworth's theorem.** For every finite partially ordered set $\alpha$, the maximum
chain size of $\alpha$ equals its minimum antichain cover size: the largest cardinality of a chain
in $\alpha$ equals the smallest number of antichains whose union is $\alpha$. -/
theorem mirsky_dual_general {α : Type*} [Fintype α] [PartialOrder α] :
    maxChainSize α = minAntichainCoverSize α := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs, hsc⟩ := exists_chain_card_eq_maxChainSize (α := α)
    obtain ⟨C, hC, hCc⟩ := exists_antichainCover_card_eq_minAntichainCoverSize (α := α)
    exact hsc ▸ hCc ▸ chain_card_le_cover s C hs hC
  · refine (minAntichainCoverSize_le_card ((Finset.range (maxChainSize α)).image fun i =>
      Finset.univ.filter fun a : α => chainHeightOf a = i) ⟨?_, fun a => ?_⟩).trans
      (Finset.card_image_le.trans_eq (Finset.card_range _))
    · intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      intro x hx y hy hne hle
      have hlt := chainHeightOf_lt (lt_of_le_of_ne hle hne)
      simp_all
    · obtain ⟨s, hs, -, hcard⟩ := exists_chain_card_eq_chainHeightOf_add_one a
      have hlt : chainHeightOf a < maxChainSize α := hcard.symm.trans_le (card_le_maxChainSize s hs)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt), by simp⟩

set_option linter.unusedDecidableInType false in
/--
**Mirsky's theorem.** For every finite partially ordered set $\alpha$, the maximum chain size of
$\alpha$ equals its minimum antichain cover size: the largest cardinality of a chain in $\alpha$
equals the smallest number of antichains whose union is $\alpha$.

Proves `Wanted` entry `mirsky_dual`.

Source: L. Mirsky, Amer. Math. Monthly 78 (1971), 876-877, DOI 10.2307/2316481.
It follows from `mirsky_dual_general`; the instance `[DecidableEq α]` is unused and keeps the
Wanted entry's shape.
-/
@[nolint unusedArguments]
theorem mirsky_dual {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α] :
    maxChainSize α = minAntichainCoverSize α :=
  mirsky_dual_general

end MathlibExt.Combinatorics.Order.FinitePosets
