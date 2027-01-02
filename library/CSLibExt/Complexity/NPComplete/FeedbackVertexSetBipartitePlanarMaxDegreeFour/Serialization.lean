/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.FanForest
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Serializing a list of links

The sites occupy the first part of the vertex range. A link at index `i` gets a fresh
middle vertex at index `n + i`, where `n` is the number of sites. Both output pairs point
from the site part to the middle part.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan

open Sum List FeedbackVertexSet

/-- Emit two incidences per link, indexing the middle vertices from `n`. -/
@[expose] public def incidences (n : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.zipIdx.flatMap fun x => [(x.1.1, n + x.2), (x.1.2, n + x.2)]

/-- A feedback vertex set instance with `n` sites, one subdivision vertex per link in
`L`, and bound `k`. -/
@[expose] public def pack (n k : ℕ) (L : List (ℕ × ℕ)) : FeedbackVertexSetInstance :=
  (n + L.length, incidences n L, k)

variable {n k : ℕ} {L : List (ℕ × ℕ)}

private theorem mem {a b : ℕ} : (a, b) ∈ incidences n L ↔
    ∃ i : Fin L.length, b = n + i.val ∧ (a = (L.get i).1 ∨ a = (L.get i).2) := by
  rw [incidences, mem_flatMap]
  constructor
  · rintro ⟨⟨x, i⟩, hi, h⟩
    obtain ⟨_, hlen, hx⟩ := mem_zipIdx hi
    simp only [zero_add] at hlen
    refine ⟨⟨i, hlen⟩, ?_⟩
    rw [hx] at h
    simp only [mem_cons, not_mem_nil, or_false, Prod.mk.injEq, Nat.sub_zero] at h
    exact h.elim (fun e => ⟨e.2, .inl e.1⟩) (fun e => ⟨e.2, .inr e.1⟩)
  · rintro ⟨i, rfl, ha⟩
    refine ⟨(L.get i, i.val), ?_, ?_⟩
    · exact mem_iff_getElem.mpr ⟨i.val, by simp, by simp [getElem_zipIdx]⟩
    · simpa using ha

private theorem nodup (hn : ∀ e ∈ L, e.1 ≠ e.2) : (incidences n L).Nodup := by
  apply nodup_flatMap.mpr
  constructor
  · rintro ⟨x, i⟩ hi
    obtain ⟨_, hlen, hx⟩ := mem_zipIdx hi
    have hm : x ∈ L := hx.symm ▸ getElem_mem _
    simpa using hn _ hm
  · rw [pairwise_iff_getElem]
    intro i j hi hj hij
    apply List.disjoint_left.mpr
    simp only [getElem_zipIdx, zero_add, mem_cons, not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> simp [hij.ne]

/-- A list of links with distinct endpoints below `n` gives a well-formed simple edge list
on subdivision, even if links repeat. -/
public theorem pack_wellFormed (h : ∀ e ∈ L, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    FeedbackVertexSet.WellFormed (pack n k L) := by
  refine ⟨nodup fun e he => (h e he).2.2, ?_⟩
  rintro ⟨a, b⟩ he
  obtain ⟨i, rfl, h'⟩ := mem.mp he
  have ha : a < n := h'.elim (fun e => e.symm ▸ (h _ (get_mem L i)).1)
    (fun e => e.symm ▸ (h _ (get_mem L i)).2.1)
  refine ⟨by change a < n + L.length; omega, by change n + i.val < n + L.length; omega,
    by change a ≠ n + i.val; omega, ?_⟩
  intro hh
  obtain ⟨j, heq, _⟩ := mem.mp hh
  change a = n + j.val at heq
  omega

variable {V E : Type} {w : Wiring V E}

/-- A list of links serialized using a bijective numbering of the sites and the middle
vertices. Only the two endpoint numbers are stored per middle. -/
@[expose] public def Lists (w : Wiring V E) (n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  ∃ (s : Site V ≃ Fin n) (m : Middle V E ≃ Fin L.length),
    ∀ i, L.get (m i) = ((s (ends w i).1).val, (s (ends w i).2).val)

private theorem ordered_pair (s : Site V ≃ Fin n) (m : Middle V E ≃ Fin L.length)
    (hl : ∀ i, L.get (m i) = ((s (ends w i).1).val, (s (ends w i).2).val))
    (x : Site V) (i : Middle V E) :
    ((s x).val, n + (m i).val) ∈ incidences n L ↔ (graph w).Adj (inl x) (inr i) := by
  rw [mem]
  change _ ↔ x = (ends w i).1 ∨ x = (ends w i).2
  constructor
  · rintro ⟨j, hj, h⟩
    have eq : m i = j := Fin.ext (Nat.add_left_cancel hj)
    rw [← eq, hl] at h
    exact h.imp (fun e => s.injective (Fin.ext e)) (fun e => s.injective (Fin.ext e))
  · intro h
    refine ⟨m i, rfl, ?_⟩
    rw [hl]
    rcases h with rfl | rfl <;> simp

/-- A serialization of a wiring whose external links have distinct end disks is well
formed and has a graph isomorphic to the fan graph for every feedback bound. -/
public theorem Lists.correct (hl : Lists w n L) (hd : ∀ e, (w e).1.1 ≠ (w e).2.1) (k : ℕ) :
    FeedbackVertexSet.WellFormed (pack n k L) ∧ Nonempty (graph w ≃g Graph (pack n k L)) := by
  obtain ⟨s, m, hm⟩ := hl
  have hb : ∀ e ∈ L, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨i, rfl⟩ := mem_iff_get.mp he
    obtain ⟨i, rfl⟩ := m.surjective i
    rw [hm]
    refine ⟨(s _).isLt, (s _).isLt, fun h => ?_⟩
    have hi := s.injective (Fin.ext h)
    rcases i with ⟨v, j⟩ | ⟨e, b⟩
    · have ne : ∀ j, (internal j).1 ≠ (internal j).2 := by decide +kernel
      exact ne j (congrArg Prod.snd hi)
    · exact hd e (Prod.mk.inj hi).1
  have side {a b} (h : (a, b) ∈ incidences n L) : a < n ∧ n ≤ b := by
    obtain ⟨i, rfl, h'⟩ := mem.mp h
    have h0 := hb _ (get_mem L i)
    rcases h' with rfl | rfl <;> exact ⟨by omega, by omega⟩
  let f := (s.sumCongr m).trans finSumFinEquiv
  refine ⟨pack_wellFormed hb, ⟨⟨f, ?_⟩⟩⟩
  rintro (x | i) (y | j)
  · change (f (inl x) ≠ f (inl y) ∧ (((s x).val, (s y).val) ∈ incidences n L ∨
      ((s y).val, (s x).val) ∈ incidences n L)) ↔ False
    exact iff_false_intro fun ⟨_, h⟩ => h.elim (fun h => (s y).isLt.not_ge (side h).2)
      (fun h => (s x).isLt.not_ge (side h).2)
  · change (f (inl x) ≠ f (inr j) ∧ (((s x).val, n + (m j).val) ∈ incidences n L ∨
      (n + (m j).val, (s x).val) ∈ incidences n L)) ↔ _
    rw [ordered_pair s m hm]
    exact ⟨fun h => h.2.resolve_right (fun e => (s x).isLt.not_ge (side e).2),
      fun h => ⟨f.injective.ne (by simp), .inl h⟩⟩
  · change (f (inr i) ≠ f (inl y) ∧ ((n + (m i).val, (s y).val) ∈ incidences n L ∨
      ((s y).val, n + (m i).val) ∈ incidences n L)) ↔ _
    rw [ordered_pair s m hm]
    exact ⟨fun h => h.2.resolve_left (fun e => (s y).isLt.not_ge (side e).2),
      fun h => ⟨f.injective.ne (by simp), .inr h⟩⟩
  · change (f (inr i) ≠ f (inr j) ∧ ((n + (m i).val, n + (m j).val) ∈ incidences n L ∨
      (n + (m j).val, n + (m i).val) ∈ incidences n L)) ↔ False
    exact iff_false_intro fun ⟨_, h⟩ => h.elim (fun e => (side e).1.not_ge (by omega))
      (fun e => (side e).1.not_ge (by omega))

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Fan
