/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import CSLibExt.Complexity.NPComplete.CubicTile.BookLayout

/-!
# Two private vertices per conflict

A label names a conflict between two original vertices. In the subdivision its two
private vertices are adjacent. An active label joins them to the respective endpoints,
and an inactive one leaves an isolated edge. Other constraints on the original set
are unchanged and need only be preserved by taking subsets.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Finset

variable {V I : Type*} {labels : Finset I} {active : I → Prop} {u v : I → V}

/-- The original vertices in `s` avoid the endpoints of every active conflict as a pair. -/
def Avoids (labels : Finset I) (active : I → Prop) (u v : I → V) (s : Finset V) : Prop :=
  ∀ i ∈ labels, active i → u i ∈ s → v i ∉ s

/-- The selected left and right interior vertices are indexed by `l` and `r`. No
interior pair is selected twice. For an active label, selecting either interior
vertex excludes the corresponding original endpoint from `s`. -/
def AlongPaths (labels : Finset I) (active : I → Prop) (u v : I → V)
    (s : Finset V) (l r : Finset I) : Prop :=
  l ⊆ labels ∧ r ⊆ labels ∧ Disjoint l r ∧
    (∀ i ∈ l, active i → u i ∉ s) ∧ (∀ i ∈ r, active i → v i ∉ s)

/-- Any set avoiding the active conflicts extends to a choice of one interior vertex
per label, including one per inactive label. -/
theorem Avoids.extend {s : Finset V} (h : Avoids labels active u v s) :
    ∃ l r, AlongPaths labels active u v s l r ∧ l.card + r.card = labels.card := by
  classical
  let p := fun i => active i ∧ u i ∈ s
  refine ⟨labels.filter (fun i => ¬p i), labels.filter p, ⟨filter_subset .., filter_subset ..,
    disjoint_left.mpr ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ hl hr => (mem_filter.mp hl).2 (mem_filter.mp hr).2
  · exact fun _ hl ha hu => (mem_filter.mp hl).2 ⟨ha, hu⟩
  · intro i hr ha
    obtain ⟨hi, _, hu⟩ := mem_filter.mp hr
    exact h i hi ha hu
  · rw [Nat.add_comm]
    exact card_filter_add_card_filter_not p

/-- From any selection on the paths, delete the left endpoints of labels missing
both interior vertices. At most one original vertex is lost per missing label,
even if different paths share endpoints. -/
theorem AlongPaths.prune {s : Finset V} {l r : Finset I}
    (h : AlongPaths labels active u v s l r) :
    ∃ t ⊆ s, Avoids labels active u v t ∧
      s.card + l.card + r.card ≤ t.card + labels.card := by
  classical
  obtain ⟨hl, hr, hd, hu, hv⟩ := h
  let missing := labels \ (l ∪ r)
  refine ⟨s \ missing.image u, sdiff_subset, ?_, ?_⟩
  · intro i hi ha hleft hright
    have hmiss : i ∈ missing := by
      refine mem_sdiff.mpr ⟨hi, fun h' => ?_⟩
      rcases mem_union.mp h' with hli | hri
      · exact hu i hli ha (mem_sdiff.mp hleft).1
      · exact hv i hri ha (mem_sdiff.mp hright).1
    exact (mem_sdiff.mp hleft).2 (mem_image_of_mem u hmiss)
  · have hcount : missing.card + (l.card + r.card) = labels.card := by
      rw [← card_union_of_disjoint hd]
      exact card_sdiff_add_card_eq_card (union_subset hl hr)
    have him : (missing.image u).card ≤ missing.card := card_image_le
    have ht := card_le_card_sdiff_add_card (s := s) (t := missing.image u)
    omega

/-- Subject to any condition on the original set preserved by taking subsets,
replacing active conflicts by paths of length three and inactive labels by isolated
edges increases the attainable threshold by exactly the number of labels. -/
theorem subdivided_iff (labels : Finset I) (active : I → Prop) (u v : I → V)
    (P : Finset V → Prop) (hP : ∀ ⦃s t⦄, t ⊆ s → P s → P t) (k : ℕ) :
    (∃ s l r, P s ∧ AlongPaths labels active u v s l r ∧
      k + labels.card ≤ s.card + l.card + r.card) ↔
    ∃ s, P s ∧ Avoids labels active u v s ∧ k ≤ s.card := by
  constructor
  · rintro ⟨s, l, r, hs, h, hk⟩
    obtain ⟨t, ht, ha, hc⟩ := h.prune
    exact ⟨t, hP ht hs, ha, by omega⟩
  · rintro ⟨s, hs, ha, hk⟩
    obtain ⟨l, r, h, hc⟩ := ha.extend
    exact ⟨s, l, r, hs, h, by omega⟩

namespace Book

/-- Independence of a set of original sites for the active conflicts. -/
def Original (onEdge : ℕ × ℕ → Prop) (s : Finset ℕ) : Prop :=
  s ⊆ range 311 ∧ ∀ e ∈ conflicts, onEdge e → e.1 ∈ s → e.2 ∉ s

/-- Independence on the 469 sites of a single book, before adding any seams. The
active labels select the lower pieces while every upper edge is retained. -/
def Expanded (odd : Bool) (onEdge : ℕ × ℕ → Prop) (t : Finset ℕ) : Prop :=
  t ⊆ range 469 ∧
    (∀ p ∈ lower odd, onEdge p.1 → p.2.1 ∈ t → p.2.2 ∉ t) ∧
    ∀ e ∈ upper odd, e.1 ∈ t → e.2 ∉ t

private def edge (odd : Bool) (i : ℕ) := (splits odd).getD i (0, 0)

private theorem index_iff {odd : Bool} {e : ℕ × ℕ} {i : ℕ} :
    (e, i) ∈ (splits odd).zipIdx ↔ i < 79 ∧ edge odd i = e := by
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  simp only
  by_cases h : i < (splits odd).length
  · simp [h, edge, ← (splits_spec odd).1]
  · simp [h, ← (splits_spec odd).1]

private theorem split_mem {odd : Bool} {i : ℕ} (h : i < 79) :
    edge odd i ∈ splits odd := by
  have hi : i < (splits odd).length := by rw [(splits_spec odd).1]; exact h
  rw [edge, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem mem_lower {odd : Bool} {e p : ℕ × ℕ} :
    (e, p) ∈ lower odd ↔
      (e ∈ conflicts ∧ e ∉ splits odd ∧ p = e) ∨
      ∃ i < 79, edge odd i = e ∧
        (p = (e.1, (middle i).1) ∨ p = ((middle i).2, e.2)) := by
  rw [lower, List.mem_append, List.mem_map, List.mem_flatMap]
  apply or_congr
  · constructor
    · rintro ⟨a, hm, he⟩
      obtain ⟨ha, hr⟩ := List.mem_filter.mp hm
      have hnot : a ∉ splits odd := by simpa using hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨ha, hnot, rfl⟩
    · rintro ⟨he, hn, rfl⟩
      exact ⟨_, List.mem_filter.mpr ⟨he, by simpa using hn⟩, rfl⟩
  · constructor
    · rintro ⟨⟨e', i⟩, hi, hp⟩
      obtain ⟨hlt, he⟩ := index_iff.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, hlt, he, Or.inl rfl⟩
      · exact ⟨i, hlt, he, Or.inr rfl⟩
    · rintro ⟨i, hi, he, hp⟩
      refine ⟨(e, i), index_iff.mpr ⟨hi, he⟩, ?_⟩
      simpa using hp

private theorem mem_upper {odd : Bool} {p : ℕ × ℕ} :
    p ∈ upper odd ↔ ∃ i < 79, middle i = p := by
  simp [upper, (splits_spec odd).1]

private def assemble (s l r : Finset ℕ) :=
  s ∪ l.image (fun i => (middle i).1) ∪ r.image (fun i => (middle i).2)

private theorem assemble_card {s : Finset ℕ} (hs : s ⊆ range 311) (l r : Finset ℕ) :
    (assemble s l r).card = s.card + l.card + r.card := by
  have h (x) (hx : x ∈ s) := mem_range.mp (hs hx)
  have hd : Disjoint s (l.image fun i => (middle i).1) := by
    rw [disjoint_left]
    rintro x hx hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    specialize h _ hx
    simp only [middle] at h
    omega
  have he : Disjoint (s ∪ l.image fun i => (middle i).1) (r.image fun i => (middle i).2) := by
    rw [disjoint_left]
    intro x hx hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    rcases mem_union.mp hx with hx | hx
    · specialize h _ hx
      simp only [middle] at h
      omega
    · obtain ⟨j, _, hj⟩ := mem_image.mp hx
      simp only [middle] at hj
      omega
  rw [assemble, card_union_of_disjoint he, card_union_of_disjoint hd,
    card_image_of_injective _ (by intro i j; simp [middle]; omega),
    card_image_of_injective _ (by intro i j; simp [middle]; omega)]

private theorem assemble_orig {s l r : Finset ℕ} {x : ℕ} (hx : x < 311) :
    x ∈ assemble s l r ↔ x ∈ s := by
  simp only [assemble, mem_union, mem_image, middle]
  grind

private theorem assemble_mid {s l r : Finset ℕ} (hs : s ⊆ range 311) (i : ℕ) :
    ((middle i).1 ∈ assemble s l r ↔ i ∈ l) ∧ ((middle i).2 ∈ assemble s l r ↔ i ∈ r) := by
  have h (x) (hx : x ∈ s) := mem_range.mp (hs hx)
  simp only [assemble, mem_union, mem_image, middle]
  grind

private theorem edge_bounds {odd : Bool} {i : ℕ} (hi : i < 79) :
    (edge odd i).1 < 311 ∧ (edge odd i).2 < 311 := by
  obtain ⟨h₁, h₂⟩ := bounds ((splits_spec odd).2.2 (split_mem hi))
  exact ⟨h₁.trans h₂, h₂⟩

variable {odd : Bool} {onEdge : ℕ × ℕ → Prop} {s t : Finset ℕ}

/-- An independent set of original sites extends to an independent set of the book
in either row parity, preserving every original choice and adding exactly 79 sites. -/
theorem Original.extend (hs : Original onEdge s) (odd : Bool) :
    ∃ t, Expanded odd onEdge t ∧ t.card = s.card + 79 ∧
      ∀ x < 311, x ∈ t ↔ x ∈ s := by
  have h : Avoids (range 79) (fun i => onEdge (edge odd i))
      (fun i => (edge odd i).1) (fun i => (edge odd i).2) s := by
    intro i hi
    exact hs.2 _ ((splits_spec odd).2.2 (split_mem (mem_range.mp hi)))
  obtain ⟨l, r, ⟨hl, hr, hd, hu, hv⟩, hc⟩ := h.extend
  refine ⟨assemble s l r, ⟨?_, ?_, ?_⟩, ?_, fun _ hx => assemble_orig hx⟩
  · intro x hx
    rw [mem_range]
    simp only [assemble, mem_union, mem_image, middle] at hx
    rcases hx with (hx | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact (mem_range.mp (hs.1 hx)).trans (by decide)
    · have := mem_range.mp (hl hi)
      omega
    · have := mem_range.mp (hr hi)
      omega
  · rintro ⟨e, p⟩ hp ha h₁ h₂
    rcases mem_lower.mp hp with ⟨he, _, rfl⟩ | ⟨i, hi, rfl, hp⟩
    · obtain ⟨hle, hb⟩ := bounds he
      exact hs.2 _ he ha ((assemble_orig (hle.trans hb)).mp h₁) ((assemble_orig hb).mp h₂)
    · obtain ⟨hx, hy⟩ := edge_bounds (odd := odd) hi
      obtain ⟨ha₁, ha₂⟩ := assemble_mid (l := l) (r := r) hs.1 i
      rcases hp with rfl | rfl
      · exact hu i (ha₁.mp h₂) ha ((assemble_orig hx).mp h₁)
      · exact hv i (ha₂.mp h₁) ha ((assemble_orig hy).mp h₂)
  · intro e he h₁ h₂
    obtain ⟨i, _, rfl⟩ := mem_upper.mp he
    obtain ⟨ha₁, ha₂⟩ := assemble_mid (l := l) (r := r) hs.1 i
    exact disjoint_left.mp hd (ha₁.mp h₁) (ha₂.mp h₂)
  · rw [assemble_card hs.1, Nat.add_assoc, hc, card_range]

/-- From any independent set in the book one can recover an independent subset
of its original sites with a loss of at most 79 vertices. -/
theorem Expanded.prune (ht : Expanded odd onEdge t) :
    ∃ s ⊆ t, Original onEdge s ∧ t.card ≤ s.card + 79 := by
  let orig := t.filter (· < 311)
  let l := (range 79).filter fun i => (middle i).1 ∈ t
  let r := (range 79).filter fun i => (middle i).2 ∈ t
  have ho : orig ⊆ range 311 := fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  have h : AlongPaths (range 79) (fun i => onEdge (edge odd i))
      (fun i => (edge odd i).1) (fun i => (edge odd i).2) orig l r := by
    refine ⟨filter_subset .., filter_subset .., disjoint_left.mpr ?_, ?_, ?_⟩
    · intro i hl hr
      obtain ⟨hi, hx⟩ := mem_filter.mp hl
      exact ht.2.2 (middle i) (mem_upper.mpr ⟨i, mem_range.mp hi, rfl⟩)
        hx (mem_filter.mp hr).2
    · intro i hl ha hx
      obtain ⟨hi, hy⟩ := mem_filter.mp hl
      exact ht.2.1 (edge odd i, (edge odd i).1, (middle i).1)
        (mem_lower.mpr (.inr ⟨i, mem_range.mp hi, rfl, .inl rfl⟩)) ha (mem_filter.mp hx).1 hy
    · intro i hr ha hy
      obtain ⟨hi, hx⟩ := mem_filter.mp hr
      exact ht.2.1 (edge odd i, (middle i).2, (edge odd i).2)
        (mem_lower.mpr (.inr ⟨i, mem_range.mp hi, rfl, .inr rfl⟩)) ha hx (mem_filter.mp hy).1
  obtain ⟨s, hs, ha, hc⟩ := h.prune
  have hst : s ⊆ t := hs.trans (filter_subset ..)
  refine ⟨s, hst, ⟨hs.trans ho, ?_⟩, ?_⟩
  · intro e he hon hx hy
    by_cases hm : e ∈ splits odd
    · obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hm
      have heq : edge odd i = e := by rw [edge, List.getD_eq_getElem _ _ hi, hEq]
      rw [(splits_spec odd).1] at hi
      rw [← heq] at hon hx hy
      exact ha i (mem_range.mpr hi) hon hx hy
    · exact ht.2.1 (e, e) (mem_lower.mpr (.inl ⟨he, hm, rfl⟩)) hon (hst hx) (hst hy)
  · have hsub : t ⊆ assemble orig l r := by
      intro x hx
      have hx' := mem_range.mp (ht.1 hx)
      by_cases hsmall : x < 311
      · exact (assemble_orig hsmall).mpr (mem_filter.mpr ⟨hx, hsmall⟩)
      · let i := (x - 311) / 2
        have hi : i ∈ range 79 := mem_range.mpr (by unfold i; omega)
        have hcases : x = (middle i).1 ∨ x = (middle i).2 := by
          simp only [middle, i]
          omega
        obtain ⟨ha₁, ha₂⟩ := assemble_mid (l := l) (r := r) ho i
        rcases hcases with he | he
        · rw [he] at hx ⊢
          exact ha₁.mpr (mem_filter.mpr ⟨hi, hx⟩)
        · rw [he] at hx ⊢
          exact ha₂.mpr (mem_filter.mpr ⟨hi, hx⟩)
    rw [card_range] at hc
    exact (card_le_card hsub).trans ((assemble_card ho l r).le.trans hc)

end Book

end MetaMathlibExt.Complexity.NPComplete.CubicTile
