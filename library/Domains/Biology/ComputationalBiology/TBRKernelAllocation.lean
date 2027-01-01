/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelBalancePairs

/-!
# Local inequalities for the budget of an agreement component

Put a signed value at each end of each restricted edge. A leaf needs eleven, an inner
vertex needs a total of minus nine, and an edge can supply at most its budget. Adding these
inequalities gives twice the component size plus eighteen, since a binary tree on `n` leaves
has `n-2` inner vertices. We do the addition by induction on clusters to avoid numbering
vertices or edges. All values are in half-units.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C A B D : Finset X} {r : X} {φ : Finset X → ℤ}

/- The value indexed by `A` is at the end of the edge on the `A` side. -/
structure Allocation (T T' : UnrootedBinaryTree X) (C : Finset X) (r : X)
    (φ : Finset X → ℤ) : Prop where
  leaf : ∀ x ∈ C, 11 ≤ φ {x}
  edge : ∀ A ∈ traces T r C, φ A + φ (C \ A) ≤ (edgeBudget T T' C A : ℤ)
  join : ∀ A ∈ traces T r C, ∀ B ∈ traces T r C, ∀ D ∈ traces T r C,
    Disjoint B D → B ∪ D = A → -9 ≤ φ A + φ (C \ B) + φ (C \ D)

noncomputable def subtree (T : UnrootedBinaryTree X) (r : X) (C A : Finset X) :=
  (traces T r C).filter (· ⊆ A)

theorem subtree_disjoint (T : UnrootedBinaryTree X) (hr : r ∈ C) (h : Disjoint B D) :
    Disjoint (subtree T r C B) (subtree T r C D) := by
  refine Finset.disjoint_left.mpr fun A ha ha' => ?_
  obtain ⟨ha, hab⟩ := Finset.mem_filter.mp ha
  obtain ⟨z, hz⟩ := ((mem_traces hr).mp ha).1
  exact Finset.disjoint_left.mp h (hab hz) ((Finset.mem_filter.mp ha').2 hz)

theorem subtree_join (hr : r ∈ C) (ha : A ∈ traces T r C) (hb : B ∈ traces T r C)
    (hd : D ∈ traces T r C) (h : Disjoint B D) (hu : B ∪ D = A) (f : Finset X → ℕ) :
    (subtree T r C B).sum f + (subtree T r C D).sum f + f A ≤ (subtree T r C A).sum f := by
  have hsub : insert A (subtree T r C B ∪ subtree T r C D) ⊆ subtree T r C A := by
    intro E he
    rw [Finset.mem_insert, Finset.mem_union] at he
    rcases he with rfl | he | he
    · exact Finset.mem_filter.mpr ⟨ha, le_rfl⟩
    · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨h₁, h₂.trans (hu ▸ Finset.subset_union_left)⟩
    · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨h₁, h₂.trans (hu ▸ Finset.subset_union_right)⟩
  have hnot : A ∉ subtree T r C B ∪ subtree T r C D := by
    obtain ⟨u, huB⟩ := ((mem_traces hr).mp hb).1
    obtain ⟨v, hvD⟩ := ((mem_traces hr).mp hd).1
    intro he
    rcases Finset.mem_union.mp he with he | he
    · exact Finset.disjoint_right.mp h hvD ((Finset.mem_filter.mp he).2
        (hu ▸ Finset.mem_union_right _ hvD))
    · exact Finset.disjoint_left.mp h huB ((Finset.mem_filter.mp he).2
        (hu ▸ Finset.mem_union_left _ huB))
  have ht := Finset.sum_le_sum_of_subset (f := f) hsub
  rwa [Finset.sum_insert hnot, Finset.sum_union (subtree_disjoint T hr h), Nat.add_comm] at ht

theorem Allocation.branch (h : Allocation T T' C r φ) (hr : r ∈ C) (hc : 1 < C.card)
    (ha : A ∈ traces T r C) :
    2 * (A.card : ℤ) + 9 + φ (C \ A) ≤ ↑((subtree T r C A).sum (edgeBudget T T' C) : ℕ) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have he := h.edge A ha
    by_cases hA : 1 < A.card
    · obtain ⟨B, hb, D, hd, hbd, hu⟩ := (traces_binary hr hc).2.2.2.2 A ha hA
      have hs : A.card = B.card + D.card := by rw [← hu, Finset.card_union_of_disjoint hbd]
      have hB := ((mem_traces hr).mp hb).1.card_pos
      have hD := ((mem_traces hr).mp hd).1.card_pos
      have hb' := ih B (Finset.ssubset_iff_subset_ne.mpr ⟨hu ▸ Finset.subset_union_left,
        fun e => by have := congrArg Finset.card e; omega⟩) hb
      have hd' := ih D (Finset.ssubset_iff_subset_ne.mpr ⟨hu ▸ Finset.subset_union_right,
        fun e => by have := congrArg Finset.card e; omega⟩) hd
      have hj := h.join A ha B hb D hd hbd hu
      have hw := subtree_join hr ha hb hd hbd hu (edgeBudget T T' C)
      omega
    · have hh := ((mem_traces hr).mp ha).1.card_pos
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
      have h₁ := h.leaf x (Finset.singleton_subset_iff.mp ((mem_traces hr).mp ha).2.1)
      have h₂ := Finset.single_le_sum (f := edgeBudget T T' C) (fun _ _ => Nat.zero_le _)
        (show {x} ∈ subtree T r C {x} from Finset.mem_filter.mpr ⟨ha, le_rfl⟩)
      change edgeBudget T T' C {x} ≤ (subtree T r C {x}).sum (edgeBudget T T' C) at h₂
      rw [Finset.card_singleton]
      omega

theorem Allocation.balanced (h : Allocation T T' C r φ) (hr : r ∈ C) (hc : 1 < C.card)
    (hag : PairsAgree T T' C) : Balanced T T' C := by
  have ha : C.erase r ∈ traces T r C := (traces_binary hr hc).1
  have hb := h.branch hr hc ha
  have hsub : subtree T r C (C.erase r) ⊆ traces T r C := Finset.filter_subset _ _
  have hle := (Finset.sum_le_sum_of_subset (f := edgeBudget T T' C) hsub).trans
    (edgeBudget_total hr hc hag)
  have he : C \ C.erase r = {r} := by ext z; by_cases hz : z = r <;> simp [hz, hr]
  rw [he, Finset.card_erase_of_mem hr] at hb
  have := h.leaf r hr
  change (subtree T r C (C.erase r)).sum (edgeBudget T T' C) ≤
    6 * (ports T C + ports T' C) + receipts T T' C + receipts T' T C at hle
  unfold Balanced
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
