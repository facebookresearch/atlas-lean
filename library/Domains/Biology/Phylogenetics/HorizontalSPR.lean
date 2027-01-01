/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.RankedTreeEdges

/-! # Horizontal subtree prune and regraft -/

@[expose] public section

open Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree

namespace Domains.Biology.Phylogenetics.RankedSPR

variable {n : ℕ} {T R : RankedHistory n} {p q i j x u k : ℕ}

/-- **Horizontal SPR at node `i`.** Prune the subtree of the child other than `x`.
Suppress `i` by making `x` a child of `p`. Subdivide the edge from `j` to `u` at
the same rank by making `i` a child of `j` and `u` a child of `i`. Every other node,
including the pruned subtree's root, keeps its parent. The target spans rank `i`.

Source: L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft",
Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorems 2 and 3,
<https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682) (not read; unverified). -/
structure Regraft (T R : RankedHistory n) (p i x j u : ℕ) : Prop where
  top : i ∈ children T p
  stay : x ∈ children T i
  target : u ∈ children T j
  below : u < i
  above : i < j
  suppress : x ∈ children R p
  graft : i ∈ children R j
  attach : u ∈ children R i
  fixed : ∀ k z, z ≠ i → z ≠ x → z ≠ u → (z ∈ children R k ↔ z ∈ children T k)

/-- Two ranked trees are HSPR neighbours if a single horizontal prune and regraft
on the first tree gives the second.

Source: L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft",
Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorems 2 and 3,
<https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682) (not read; unverified). -/
def HSPRMove (T R : RankedHistory n) : Prop := ∃ p i x j u, Regraft T R p i x j u

/-- The reverse move suppresses the new attachment and restores the old one. -/
theorem Regraft.symm (h : Regraft T R p i x j u) : Regraft R T j i u p x :=
  ⟨h.graft, h.attach, h.suppress, (bounds h.stay).2.2, (bounds h.top).2.2,
    h.target, h.top, h.stay, fun k z hi hu hx => (h.fixed k z hi hx hu).symm⟩

/-- A horizontal move changes the parent of the child left in place. -/
theorem Regraft.lost (h : Regraft T R p i x j u) : x ∉ children R i :=
  fun hx => (bounds h.top).2.2.ne (parent_unique hx h.suppress)

/-- The move exchanges exactly one child at the attachment rank. -/
theorem Regraft.at_node (h : Regraft T R p i x j u) (z : ℕ) :
    z ∈ children R i ↔ z = u ∨ z ∈ children T i ∧ z ≠ x := by
  by_cases hu : z = u
  · subst z
    exact iff_of_true h.attach (.inl rfl)
  by_cases hx : z = x
  · subst z
    simp [h.lost, hu]
  by_cases hi : z = i
  · subst z
    have no (A : RankedHistory n) : i ∉ children A i := fun h => (bounds h).2.2.false
    simp [no, hu]
  simp [h.fixed _ _ hi hx hu, hu, hx]

/-- Lower mergers are unaffected by horizontal regrafting. -/
theorem Regraft.below_eq (h : Regraft T R p i x j u) (hk : k < i) :
    children R k = children T k := by
  ext z
  have hip := (bounds h.top).2.2
  have hij := h.above
  by_cases hi : z = i
  · subst z
    exact iff_of_false (fun a => by have := bounds a; omega) (fun a => by have := bounds a; omega)
  by_cases hx : z = x
  · subst z
    exact iff_of_false (fun a => by have := parent_unique a h.suppress; omega)
      (fun a => by have := parent_unique a h.stay; omega)
  by_cases hu : z = u
  · subst z
    exact iff_of_false (fun a => by have := parent_unique a h.attach; omega)
      (fun a => by have := parent_unique a h.target; omega)
  exact h.fixed _ _ hi hx hu

/-- The exact change to the directed edge set in a horizontal move. The old parent
and the upper endpoint of the target may coincide.

Source: L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft",
Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorems 2 and 3,
<https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682) (not read; unverified). -/
theorem Regraft.edges_eq (h : Regraft T R p i x j u) :
    edges R = edges T \ {(p, i), (i, x), (j, u)} ∪ {(p, x), (j, i), (i, u)} := by
  ext ⟨k, z⟩
  simp only [edges, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · intro hz
    by_cases hi : z = i
    · subst z
      exact .inr (.inr (.inl ⟨parent_unique hz h.graft, rfl⟩))
    by_cases hx : z = x
    · subst z
      exact .inr (.inl ⟨parent_unique hz h.suppress, rfl⟩)
    by_cases hu : z = u
    · subst z
      exact .inr (.inr (.inr ⟨parent_unique hz h.attach, rfl⟩))
    exact .inl ⟨(h.fixed k z hi hx hu).mp hz, by simp [hi, hx, hu]⟩
  · rintro (⟨hz, hd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine (h.fixed k z ?_ ?_ ?_).mpr hz <;> rintro rfl
      · exact hd (.inl ⟨parent_unique hz h.top, rfl⟩)
      · exact hd (.inr (.inl ⟨parent_unique hz h.stay, rfl⟩))
      · exact hd (.inr (.inr ⟨parent_unique hz h.target, rfl⟩))
    · exact h.suppress
    · exact h.graft
    · exact h.attach

private theorem loss_of_gain (h : x ∈ children R p) (hn : x ∉ children T p) :
    ∃ z ∈ children T p, z ∉ children R p := by
  by_contra! he
  have hs : children T p ⊆ children R p := fun _ => he _
  exact hn ((eq_of_subset_of_card_le hs (by rw [card_children, card_children])).symm ▸ h)

/-- **Edge-set characterization of horizontal SPR.** Given the displayed relation between
the directed edge sets of two ranked trees, the trees are HSPR neighbours exactly when
the three edges specified for removal exist and the target edge spans the indicated
rank. Internal identifiers start at `n`, above every leaf, so `u < i ∧ i < j` compares
ranks once `i` and `j` are parents.

Source: L. Collienne, C. Whidden, A. Gavryushkin, "Ranked subtree prune and regraft",
Bulletin of Mathematical Biology 86 (2024) 24, Section 2, Theorems 2 and 3,
<https://doi.org/10.1007/s11538-023-01244-2> (PMC10830682) (not read; unverified). -/
theorem hsprMove_iff_of_edges_eq
    (he : edges R = edges T \ {(p, i), (i, x), (j, u)} ∪ {(p, x), (j, i), (i, u)}) :
    HSPRMove T R ↔ (p, i) ∈ edges T ∧ (i, x) ∈ edges T ∧ (j, u) ∈ edges T ∧ u < i ∧ i < j := by
  have step (a b : ℕ) : b ∈ children R a ↔
      (b ∈ children T a ∧ ¬(a = p ∧ b = i ∨ a = i ∧ b = x ∨ a = j ∧ b = u)) ∨
      a = p ∧ b = x ∨ a = j ∧ b = i ∨ a = i ∧ b = u := by
    change (a, b) ∈ edges R ↔ _
    rw [he]
    simp only [edges, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
  have rx := (step p x).mpr (.inr (.inl ⟨rfl, rfl⟩))
  have ri := (step j i).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have ru := (step i u).mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  have hui := (bounds ru).2.2
  have hij := (bounds ri).2.2
  have lost {a b} (hb : b ∈ children T a) (hr : b ∉ children R a) :
      a = p ∧ b = i ∨ a = i ∧ b = x ∨ a = j ∧ b = u :=
    by_contra fun hf => hr ((step a b).mpr (.inl ⟨hb, hf⟩))
  constructor
  · rintro ⟨p', i', x', j', u', h⟩
    have h₁ := lost h.stay h.lost
    have h₂ := lost h.target (fun h' => h.above.ne (parent_unique h.attach h'))
    have hne := h.above.ne
    have hix : x ∈ children T i ∧ x ∉ children R i := by
      by_contra nope
      have hu : u ∈ children T i := by
        by_contra hu
        obtain ⟨z, hz, hr⟩ := loss_of_gain ru hu
        have := lost hz hr
        have := (bounds hz).2.2
        grind
      have hju : u ∉ children T j := fun hj => hij.ne (parent_unique hu hj)
      have := h.stay
      have := h.lost
      have := h.target
      have : u' ∉ children R j' := fun h' => h.above.ne (parent_unique h.attach h')
      grind
    have hpi : p ≠ i := by rintro rfl; exact hix.2 rx
    have hju : u ∈ children T j := by
      obtain ⟨z, hz, ht⟩ := loss_of_gain hix.1 hix.2
      have heq : z = u := by have := (step i z).mp hz; grind
      subst z
      obtain ⟨a, ha⟩ := exists_parent T (x := u) (by have := bounds ri; omega)
      have := lost ha (fun h' => ht ((parent_unique h' ru) ▸ ha))
      have hxu : x ≠ u := fun he => hix.2 (he.symm ▸ ru)
      grind
    have htop : i ∈ children T p := by
      by_cases e : p = j
      · subst p
        obtain ⟨a, ha⟩ := exists_parent T (x := i) (by have := bounds ri; omega)
        by_cases ha' : i ∈ children R a
        · rwa [← parent_unique ha' ri]
        have := lost ha ha'
        have := (bounds ha).2.2
        grind
      · obtain ⟨z, hz, hr⟩ := loss_of_gain rx (fun h' => hpi (parent_unique h' hix.1))
        have := lost hz hr
        grind
    exact ⟨htop, hix.1, hju, hui, hij⟩
  · rintro ⟨hp, hx, hu, _, _⟩
    refine ⟨p, i, x, j, u, hp, hx, hu, hui, hij, rx, ri, ru, ?_⟩
    intro k z hi hx' hu'
    simp [step, hi, hx', hu']

end Domains.Biology.Phylogenetics.RankedSPR
