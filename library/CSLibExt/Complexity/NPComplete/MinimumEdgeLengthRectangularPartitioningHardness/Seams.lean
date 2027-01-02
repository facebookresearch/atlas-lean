/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Bonds
import Mathlib.Data.List.Perm.Basic

/-!
# Gluing along thin contacts

Process one request to retain an adjacency at a time. Joining the two bars across it does
not obstruct the remaining requests: a bar thin along both axes would be a single cell,
where the hypotheses already exclude a turn. No choice of an order on paths is needed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Core

/-- A rectangle has transverse size one for axis `v`. -/
@[expose] public def Thin (r : Rect) (v : Bool) : Prop := (if v then r.2.2.1 else r.2.2.2) = 1

/-- The cell `p` is either endpoint of `e`. -/
@[expose] public def Touch (e : Edge) (p : Cell) : Prop := p = e.1 ∨ p = step e.1 e.2

/-- Two selected edges that meet must have the same axis. -/
@[expose] public def Straight (S : Finset Edge) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, ∀ p, Touch e p → Touch f p → e.2 = f.2

/-- Each endpoint of a requested edge lies in a rectangle with the required thinness. -/
@[expose] public def Ready (S : Finset Edge) (rs : List Rect) : Prop :=
  ∀ e ∈ S, ∀ p, Touch e p → ∃ r ∈ rs, inRect r p ∧ Thin r e.2

private theorem bars {e : Edge} {r t : Rect} (hr : inRect r e.1) (ht : inRect t (step e.1 e.2))
    (nr : ¬inRect r (step e.1 e.2)) (nt : ¬inRect t e.1) (wr : Thin r e.2) (wt : Thin t e.2) :
    ∃ j, Thin j e.2 ∧ ∀ p, inRect j p ↔ inRect r p ∨ inRect t p := by
  obtain ⟨a, v⟩ := e
  obtain ⟨x, y, w, h⟩ := r
  obtain ⟨x', y', w', h'⟩ := t
  cases v
  · refine ⟨(x, y, w + w', 1), rfl, fun p => ?_⟩
    simp [step, inRect, Thin] at *
    omega
  · refine ⟨(x, y, 1, h + h'), rfl, fun p => ?_⟩
    simp [step, inRect, Thin] at *
    omega

private theorem same_axis {S : Finset Edge} (hs : Straight S) {e f : Edge} (he : e ∈ S)
    (hf : f ∈ S) {r : Rect} {p q : Cell} (hp : Touch e p) (hq : Touch f q)
    (hr : inRect r p) (ht : inRect r q) (wr : Thin r e.2) (wt : Thin r f.2) : e.2 = f.2 := by
  by_contra h
  have eq : p = q := by
    simp only [inRect, Bool.and_eq_true, decide_eq_true_eq] at hr ht
    cases hv : e.2 <;> cases hw : f.2 <;> simp [Thin, hv, hw] at wr wt h <;>
      apply Prod.ext <;> omega
  exact h (hs _ he _ hf p hp (eq.symm ▸ hq))

private theorem replace_pair {P : List Cell} {rs us : List Rect} {r t j : Rect}
    (part : IsRectPartition P rs) (perm : rs.Perm (r :: t :: us))
    (union : ∀ p, inRect j p ↔ inRect r p ∨ inRect t p) :
    IsRectPartition P (j :: us) ∧ kept rs ⊆ kept (j :: us) := by
  have hd := (perm.pairwise_iff (fun h p e => h p e.symm)).mp part.2.1
  obtain ⟨hd₁, hd'⟩ := List.pairwise_cons.mp hd
  obtain ⟨hd₂, hu⟩ := List.pairwise_cons.mp hd'
  have lift (a) (ha : a ∈ rs) : ∃ b ∈ j :: us, ∀ p, inRect a p → inRect b p := by
    rcases List.mem_cons.mp (perm.mem_iff.mp ha) with rfl | h
    · exact ⟨j, .head _, fun p hp => (union p).mpr (.inl hp)⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨j, .head _, fun p hp => (union p).mpr (.inr hp)⟩
    exact ⟨a, List.mem_cons_of_mem _ h, fun _ => id⟩
  refine ⟨⟨?_, List.pairwise_cons.mpr ⟨?_, hu⟩, ?_⟩, ?_⟩
  · intro a ha p hp
    rcases List.mem_cons.mp ha with rfl | hm
    · rcases (union p).mp hp with h | h
      · exact part.1 r (perm.symm.subset (.head _)) p h
      · exact part.1 t (perm.symm.subset (.tail _ (.head _))) p h
    exact part.1 a (perm.symm.subset (.tail _ (.tail _ hm))) p hp
  · intro a ha p h
    rcases (union p).mp h.1 with hp | hp
    · exact hd₁ a (.tail _ ha) p ⟨hp, h.2⟩
    · exact hd₂ a ha p ⟨hp, h.2⟩
  · intro p hp
    obtain ⟨a, ha, h⟩ := part.2.2 p hp
    obtain ⟨b, hb, sub⟩ := lift _ ha
    exact ⟨b, hb, sub _ h⟩
  · intro e he
    obtain ⟨a, ha, hp, hq⟩ := mem_kept.mp he
    obtain ⟨b, hb, sub⟩ := lift _ ha
    exact mem_kept.mpr ⟨b, hb, sub _ hp, sub _ hq⟩

private theorem merge {P : List Cell} {rs : List Rect} (part : IsRectPartition P rs)
    {S : Finset Edge} (hs : Straight S) (ha : Ready S rs) {e : Edge} (he : e ∈ S) :
    ∃ ts, IsRectPartition P ts ∧ Ready S ts ∧ kept rs ⊆ kept ts ∧ e ∈ kept ts := by
  by_cases h : e ∈ kept rs
  · exact ⟨rs, part, ha, Finset.Subset.refl _, h⟩
  obtain ⟨r, hr, hp, wr⟩ := ha e he _ (.inl rfl)
  obtain ⟨t, ht, hq, wt⟩ := ha e he _ (.inr rfl)
  have nr : ¬inRect r (step e.1 e.2) := fun hg => h (mem_kept.mpr ⟨r, hr, hp, hg⟩)
  have nt : ¬inRect t e.1 := fun hg => h (mem_kept.mpr ⟨t, ht, hg, hq⟩)
  obtain ⟨j, wj, hu⟩ := bars hp hq nr nt wr wt
  have tr : t ≠ r := by rintro rfl; exact nt hp
  let us := (rs.erase r).erase t
  have perm : rs.Perm (r :: t :: us) := (List.perm_cons_erase hr).trans
    (.cons r (List.perm_cons_erase ((List.mem_erase_of_ne tr).mpr ht)))
  obtain ⟨hj, hsub⟩ := replace_pair part perm hu
  refine ⟨j :: us, hj, ?_, hsub,
    mem_kept.mpr ⟨j, .head _, (hu _).mpr (.inl hp), (hu _).mpr (.inr hq)⟩⟩
  intro f hf p hpf
  obtain ⟨a, ha', hap, wa⟩ := ha f hf p hpf
  rcases List.mem_cons.mp (perm.mem_iff.mp ha') with rfl | hm
  · have eq := same_axis hs he hf (.inl rfl) hpf hp hap wr wa
    exact ⟨j, .head _, (hu _).mpr (.inl hap), eq ▸ wj⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · have eq := same_axis hs he hf (.inr rfl) hpf hq hap wt wa
    exact ⟨j, .head _, (hu _).mpr (.inr hap), eq ▸ wj⟩
  exact ⟨a, .tail _ hm, hap, wa⟩

/-- Any straight set of edge requests with thin endpoints can be honored by a partition
without losing any edge already retained by the original partition. -/
public theorem glue {P : List Cell} {rs : List Rect} (part : IsRectPartition P rs)
    {S : Finset Edge} (hs : Straight S) (ha : Ready S rs) :
    ∃ ts, IsRectPartition P ts ∧ kept rs ⊆ kept ts ∧ S ⊆ kept ts := by
  induction S using Finset.induction_on generalizing rs with
  | empty => exact ⟨rs, part, Finset.Subset.refl _, Finset.empty_subset _⟩
  | insert e S _ ih =>
    obtain ⟨ts, pt, ht, hsub, he⟩ := merge part hs ha (Finset.mem_insert_self e S)
    have st : Straight S := fun a ha b hb =>
      hs a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have ready : Ready S ts := fun a ha => ht a (Finset.mem_insert_of_mem ha)
    obtain ⟨us, pu, htu, hu⟩ := ih pt st ready
    exact ⟨us, pu, hsub.trans htu, Finset.insert_subset_iff.mpr ⟨htu he, hu⟩⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Core
