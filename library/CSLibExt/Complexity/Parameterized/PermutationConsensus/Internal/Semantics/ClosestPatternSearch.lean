/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestAssignment
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSupport
public import Mathlib.Data.Finset.Prod

/-! # Closest Pattern Search -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm Function

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
lemma assignmentCost_independent (a : Perm β) (B : Perm (α ⊕ β))
    (p : β → Option α) {r s : β ↪ α} (hr : Compatible p r) (hs : Compatible p s) :
    assignmentCost a B p r hr = assignmentCost a B p s hs := by
  have he : labelEmbedding p r hr = labelEmbedding p s hs := by
    ext i
    rfl
  simp only [assignmentCost, he]

def freeSlots (p : β → Option α) : Finset β := Finset.univ.filter fun i => p i = none

def realSupport (B : Perm (α ⊕ β)) : Finset α :=
  Finset.univ.filter fun v => B (Sum.inl v) ≠ Sum.inl v

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
lemma mem_freeSlots (p : β → Option α) (i : β) : i ∈ freeSlots p ↔ p i = none := by
  simp [freeSlots]

omit [Fintype β] in
lemma mem_realSupport (B : Perm (α ⊕ β)) (v : α) :
    v ∈ realSupport B ↔ B (Sum.inl v) ≠ Sum.inl v := by
  simp [realSupport]

omit [Fintype α] [DecidableEq α] in
lemma freeSlots_update (p : β → Option α) (i : β) (v : α) :
    freeSlots (update p i (some v)) = (freeSlots p).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mem_freeSlots, update_self]
  · simp [mem_freeSlots, h]

noncomputable def branchChoices (p : β → Option α) (B : Perm (α ⊕ β)) : List (β × α) :=
  (freeSlots p).toList ×ˢ (realSupport B).toList

lemma mem_branchChoices (p : β → Option α) (B : Perm (α ⊕ β)) (i : β) (v : α) :
    (i,v) ∈ branchChoices p B ↔ p i = none ∧ B (Sum.inl v) ≠ Sum.inl v := by
  simp [branchChoices, mem_freeSlots, mem_realSupport]

lemma length_branchChoices_le (p : β → Option α) (B : Perm (α ⊕ β)) :
    (branchChoices p B).length ≤ Fintype.card β * (2 * moveCount B) := by
  rw [branchChoices, List.length_product, Finset.length_toList, Finset.length_toList]
  apply Nat.mul_le_mul (Finset.card_le_univ _)
  have hs : (realSupport B).map (Function.Embedding.inl : α ↪ (α ⊕ β)) ⊆ B.support := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    exact mem_support.mpr ((mem_realSupport _ _).mp hv)
  exact (by simpa only [Finset.card_map] using Finset.card_le_card hs :
    (realSupport B).card ≤ B.support.card).trans (support_card_le_twice_moveCount B)

variable (a : Perm β) (rad : ℕ) (targets : List (Perm (α ⊕ β)))
variable (good : (β ↪ α) → Prop)

-- Keep the two local computations abstract here: the normal implementation
-- finds a completion using an increasing-gap scan, then tests orbit counts
-- with the unfilled labels mapped to distinct dummy symbols.
def patternSearch (choices : (β → Option α) → Perm (α ⊕ β) → List (β × α))
    (canComplete : (β → Option α) → Bool)
    (costAbove : (β → Option α) → Perm (α ⊕ β) → Bool) :
    ℕ → (β → Option α) → Bool
  | n, p =>
    if canComplete p then
      match targets.find? (costAbove p) with
      | none => true
      | some B =>
        match n with
        | 0 => false
        | n+1 => (choices p B).any fun (i,v) =>
          patternSearch choices canComplete costAbove n (update p i (some v))
    else false

omit [DecidableEq α] in
lemma patternSearch_eq_true_iff
    (choices : (β → Option α) → Perm (α ⊕ β) → List (β × α))
    (hchoices : ∀ p B i v, (i, v) ∈ choices p B ↔ p i = none ∧ B (Sum.inl v) ≠ Sum.inl v)
    (canComplete : (β → Option α) → Bool)
    (costAbove : (β → Option α) → Perm (α ⊕ β) → Bool)
    (hC : ∀ p, canComplete p = true ↔ ∃ r, Compatible p r ∧ good r)
    (hcost : ∀ p B r (h : Compatible p r),
      costAbove p B = true ↔ rad < assignmentCost a B p r h)
    (hfix : ∀ B ∈ targets, ∀ i, B (Sum.inr i) = Sum.inr i)
    (fuel : ℕ) (p : β → Option α) (hfuel : (freeSlots p).card ≤ fuel) :
    patternSearch targets choices canComplete costAbove fuel p = true ↔
      ∃ r, Compatible p r ∧ good r ∧
        ∀ B ∈ targets, assignmentCost a B (full r) r (compatible_full r) ≤ rad := by
  classical
  induction fuel generalizing p with
  | zero =>
    by_cases h : canComplete p = true
    · obtain ⟨r,hr,hg⟩ := (hC p).mp h
      have hfilled (i : β) : p i ≠ none := by
        intro hi
        have hm := (mem_freeSlots p i).mpr hi
        have hpos := Finset.card_pos.mpr ⟨i,hm⟩
        omega
      cases hfind : targets.find? (costAbove p) with
      | none =>
        rw [patternSearch, ite_eq_left h, hfind]
        refine ⟨fun _ => ⟨r,hr,hg,?_⟩, fun _ => rfl⟩
        intro B hB
        have hle := Nat.le_of_not_gt (fun hgt =>
          (List.find?_eq_none.mp hfind) B hB ((hcost p B r hr).mpr hgt))
        exact ((cost_completion a B r p hr (hfix B hB)).1).trans hle
      | some B =>
        rw [patternSearch, ite_eq_left h, hfind]
        refine ⟨by simp, ?_⟩
        rintro ⟨s,hs,_,hall⟩
        have hB := List.mem_of_find?_eq_some hfind
        obtain ⟨i,hi,_⟩ := failing_target_forces_branch a B s p hs (hfix B hB) rad
          ((hcost p B s hs).mp (List.find?_some hfind)) (hall B hB)
        exact (hfilled i hi).elim
    · rw [patternSearch, ite_eq_right h]
      refine ⟨by simp, ?_⟩
      rintro ⟨r,hr,hg,_⟩
      exact (h ((hC p).mpr ⟨r,hr,hg⟩)).elim
  | succ n ih =>
    by_cases h : canComplete p = true
    · obtain ⟨r,hr,hg⟩ := (hC p).mp h
      cases hfind : targets.find? (costAbove p) with
      | none =>
        rw [patternSearch, ite_eq_left h, hfind]
        refine ⟨fun _ => ⟨r,hr,hg,?_⟩, fun _ => rfl⟩
        intro B hB
        have hle := Nat.le_of_not_gt (fun hgt =>
          (List.find?_eq_none.mp hfind) B hB ((hcost p B r hr).mpr hgt))
        exact ((cost_completion a B r p hr (hfix B hB)).1).trans hle
      | some B =>
        rw [patternSearch, ite_eq_left h, hfind, List.any_eq_true]
        have hNext (i : β) (v : α) (hi : p i = none) :
            (freeSlots (update p i (some v))).card ≤ n := by
          rw [freeSlots_update, Finset.card_erase_of_mem ((mem_freeSlots p i).mpr hi)]
          omega
        constructor
        · rintro ⟨⟨i,v⟩, hm, ht⟩
          have hi := ((hchoices p B i v).mp hm).1
          obtain ⟨s,hs,hsG,hsAll⟩ := (ih _ (hNext i v hi)).mp ht
          refine ⟨s,?_,hsG,hsAll⟩
          intro j w hj
          have hne : j ≠ i := by rintro rfl; rw [hi] at hj; cases hj
          exact hs j w (by simpa only [update_of_ne hne] using hj)
        · rintro ⟨s,hs,hsG,hsAll⟩
          have hB := List.mem_of_find?_eq_some hfind
          obtain ⟨i,hi,hm⟩ := failing_target_forces_branch a B s p hs (hfix B hB) rad
            ((hcost p B s hs).mp (List.find?_some hfind)) (hsAll B hB)
          refine ⟨(i,s i), (hchoices p B i (s i)).mpr ⟨hi,hm⟩, ?_⟩
          exact (ih _ (hNext i (s i) hi)).mpr ⟨s,compatible_fill hs i,hsG,hsAll⟩
    · rw [patternSearch, ite_eq_right h]
      refine ⟨by simp, ?_⟩
      rintro ⟨r,hr,hg,_⟩
      exact (h ((hC p).mpr ⟨r,hr,hg⟩)).elim

end Cslib.Complexity.PermutationConsensus.ClosestSearch
