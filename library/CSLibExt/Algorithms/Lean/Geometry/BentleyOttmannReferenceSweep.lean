/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.BentleyOttmann
-- Reuse the private extraction and finiteness lemmas of the sweep modules.
import all CSLibExt.Algorithms.Lean.Geometry.BentleyOttmann
import all CSLibExt.Algorithms.Lean.Geometry.SegmentSweepAdjacency
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Correctness and live slots of the Bentley–Ottmann reference sweep

We prove `bentleyOttmann_referenceSweep`: on `n` real segments in general position, the reference
sweep of `CSLibExt.Algorithms.Lean.Geometry.BentleyOttmann` reports every intersection point
exactly once, in increasing abscissa order, after extracting `2 * n + m` events, where `m` is the
number of reports, and every reachable state uses at most `4 * n` status and queue slots.

The proof is an induction over the events, as in Mount's correctness argument (Lecture 4, p. 29).
After the events with abscissa at most `c`, the status lists the segments active just after `c`
from bottom to top, the queue holds exactly the later endpoint events and the later crossings of
adjacent pairs, and the points reported so far are the intersection points with abscissa at most
`c`, in increasing order. The next extracted event is the next event point of the whole sweep: if
the first event point after `c` is an intersection point, then by
`crossing_segments_adjacent_before_meeting` its two segments are adjacent in the status, so their
crossing is already queued. Each of the three status updates keeps the invariant, and the number
of event points ahead of the sweep decreases, so the run ends within the fuel of `sweep`. The
live-slot bound follows from the invariant and `live_slots_le`.

## References

* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 4, pp. 25–29)][mount2020cmsc754]
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry.BentleyOttmann

open AnySegments

/-! ### Keys of adjacent pairs -/

private theorem mem_of_pairKey_eq {n : ℕ} {a b c d : Fin n} (h : pairKey a b = pairKey c d) :
    a = c ∨ a = d := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [pairKey] at h1 h2
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at h1
    rcases min_choice c d with hc | hc <;> rw [hc] at h1 <;> simp [h1]
  · rw [max_eq_left hab] at h2
    rcases max_choice c d with hc | hc <;> rw [hc] at h2 <;> simp [h2]

private theorem pairKey_fst_le {n : ℕ} (a b : Fin n) : (pairKey a b).1 ≤ (pairKey a b).2 :=
  min_le_max

@[simp] private theorem link_none_left {n : ℕ} (o : Option (Fin n)) : link none o = [] := by
  cases o <;> rfl

@[simp] private theorem link_none_right {n : ℕ} (o : Option (Fin n)) : link o none = [] := by
  cases o <;> rfl

@[simp] private theorem link_some_some {n : ℕ} (a b : Fin n) :
    link (some a) (some b) = [pairKey a b] := rfl

private theorem mem_link {n : ℕ} {k : Fin n × Fin n} {o₁ o₂ : Option (Fin n)} :
    k ∈ link o₁ o₂ ↔ ∃ a ∈ o₁, ∃ b ∈ o₂, k = pairKey a b := by
  cases o₁ <;> cases o₂ <;> simp

private theorem link_nodup {n : ℕ} (o₁ o₂ : Option (Fin n)) : (link o₁ o₂).Nodup := by
  cases o₁ <;> cases o₂ <;> simp

private theorem adjacentKeys_cons {n : ℕ} (a : Fin n) (l : List (Fin n)) :
    adjacentKeys (a :: l) = link (some a) l.head? ++ adjacentKeys l := by
  cases l with
  | nil => rfl
  | cons b l => simp [adjacentKeys]

private theorem adjacentKeys_append {n : ℕ} (l₁ l₂ : List (Fin n)) :
    adjacentKeys (l₁ ++ l₂) = adjacentKeys l₁ ++ link l₁.getLast? l₂.head? ++ adjacentKeys l₂ := by
  induction l₁ with
  | nil => simp [adjacentKeys]
  | cons a l ih =>
    rw [List.cons_append, adjacentKeys_cons, ih, adjacentKeys_cons]
    cases l with
    | nil => simp [adjacentKeys]
    | cons b l => simp

private theorem mem_adjacentKeys_append {n : ℕ} {k : Fin n × Fin n} {l₁ l₂ : List (Fin n)} :
    k ∈ adjacentKeys (l₁ ++ l₂) ↔
      k ∈ adjacentKeys l₁ ∨ k ∈ link l₁.getLast? l₂.head? ∨ k ∈ adjacentKeys l₂ := by
  simp [adjacentKeys_append]

private theorem mem_adjacentKeys_cons {n : ℕ} {k : Fin n × Fin n} {a : Fin n} {l : List (Fin n)} :
    k ∈ adjacentKeys (a :: l) ↔ k ∈ link (some a) l.head? ∨ k ∈ adjacentKeys l := by
  simp [adjacentKeys_cons]

private theorem mem_adjacentKeys {n : ℕ} {k : Fin n × Fin n} {l : List (Fin n)} :
    k ∈ adjacentKeys l ↔ ∃ B u v A, l = B ++ u :: v :: A ∧ k = pairKey u v := by
  induction l with
  | nil => simp [adjacentKeys]
  | cons a l ih =>
    rw [mem_adjacentKeys_cons, ih]
    constructor
    · rintro (hk | ⟨B, u, v, A, rfl, rfl⟩)
      · obtain ⟨a', ha', b, hb, rfl⟩ := mem_link.mp hk
        cases l with
        | nil => simp at hb
        | cons c l =>
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha' hb
          subst ha' hb
          exact ⟨[], _, _, l, rfl, rfl⟩
      · exact ⟨a :: B, u, v, A, rfl, rfl⟩
    · rintro ⟨B, u, v, A, hl, rfl⟩
      cases B with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact Or.inl (mem_link.mpr ⟨a, rfl, v, rfl, rfl⟩)
      | cons b B =>
        simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact Or.inr ⟨B, u, v, A, rfl, rfl⟩

private theorem pairKey_mem_adjacentKeys {n : ℕ} (B A : List (Fin n)) (u v : Fin n) :
    pairKey u v ∈ adjacentKeys (B ++ u :: v :: A) :=
  mem_adjacentKeys.mpr ⟨B, u, v, A, rfl, rfl⟩

private theorem mem_of_pairKey_mem_adjacentKeys {n : ℕ} {a b : Fin n} {l : List (Fin n)}
    (h : pairKey a b ∈ adjacentKeys l) : a ∈ l ∧ b ∈ l := by
  obtain ⟨B, u, v, A, rfl, huv⟩ := mem_adjacentKeys.mp h
  have hu : u ∈ B ++ u :: v :: A := by simp
  have hv : v ∈ B ++ u :: v :: A := by simp
  constructor
  · rcases mem_of_pairKey_eq huv with rfl | rfl <;> assumption
  · rw [pairKey_comm] at huv
    rcases mem_of_pairKey_eq huv with rfl | rfl <;> assumption

private theorem fst_le_snd_of_mem_adjacentKeys {n : ℕ} {k : Fin n × Fin n} {l : List (Fin n)}
    (h : k ∈ adjacentKeys l) : k.1 ≤ k.2 := by
  obtain ⟨B, u, v, A, -, rfl⟩ := mem_adjacentKeys.mp h
  exact pairKey_fst_le u v

/-- In a strictly sorted list, two members with no member strictly between their values are
consecutive. -/
private theorem pairKey_mem_adjacentKeys_of_between {n : ℕ} {f : Fin n → ℝ} {L : List (Fin n)}
    (hL : L.Pairwise fun a b => f a < f b) {u v : Fin n} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v)
    (hno : ∀ w ∈ L, f w ∉ Set.Ioo (min (f u) (f v)) (max (f u) (f v))) :
    pairKey u v ∈ adjacentKeys L := by
  obtain ⟨a, b, A, M, B, hab, rfl⟩ := exists_append_of_mem_of_mem hu hv huv
  have hkey : pairKey a b = pairKey u v := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pairKey_comm _ _
  cases M with
  | nil => simpa [hkey] using pairKey_mem_adjacentKeys A B a b
  | cons m M =>
    exfalso
    have h1 := (List.pairwise_append.mp hL).2.1
    rw [List.pairwise_cons] at h1
    have ham : f a < f m := h1.1 m (by simp)
    have h2 := h1.2
    rw [List.cons_append, List.pairwise_cons] at h2
    have hmb : f m < f b := h2.1 b (by simp)
    have hmin : min (f u) (f v) = f a ∧ max (f u) (f v) = f b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨min_eq_left (ham.trans hmb).le, max_eq_right (ham.trans hmb).le⟩
      · exact ⟨min_eq_right (ham.trans hmb).le, max_eq_left (ham.trans hmb).le⟩
    exact hno m (by simp) (by rw [hmin.1, hmin.2]; exact ⟨ham, hmb⟩)

/-! ### Local updates of the status -/

/-- What a status patch does to the list of adjacent pairs. -/
private structure PatchSpec {n : ℕ} (old : List (Fin n)) (patch : Patch n) : Prop where
  nodup : patch.status.Nodup
  adj : ∀ k, k ∈ adjacentKeys patch.status ↔
    (k ∈ adjacentKeys old ∧ k ∉ patch.removed) ∨ k ∈ patch.added
  disj : ∀ k ∈ patch.added, k ∈ adjacentKeys old → k ∈ patch.removed
  added_nodup : patch.added.Nodup

private theorem start_logic {P₁ N₁ N₂ P₄ Q : Prop} (h1 : P₁ → ¬Q) (h2 : P₄ → ¬Q) :
    (P₁ ∨ N₁ ∨ N₂ ∨ P₄) ↔ ((P₁ ∨ Q ∨ P₄) ∧ ¬Q) ∨ (N₁ ∨ N₂) := by
  tauto

private theorem finish_logic {P₁ N P₄ Q₁ Q₂ : Prop} (h1 : P₁ → ¬Q₁ ∧ ¬Q₂)
    (h2 : P₄ → ¬Q₁ ∧ ¬Q₂) :
    (P₁ ∨ N ∨ P₄) ↔ ((P₁ ∨ Q₁ ∨ Q₂ ∨ P₄) ∧ ¬(Q₁ ∨ Q₂)) ∨ N := by
  tauto

private theorem crossing_logic {P₁ N₁ K N₂ P₄ Q₁ Q₂ : Prop} (h1 : P₁ → ¬Q₁ ∧ ¬Q₂)
    (h2 : P₄ → ¬Q₁ ∧ ¬Q₂) (h3 : K → ¬Q₁ ∧ ¬Q₂) :
    (P₁ ∨ N₁ ∨ K ∨ N₂ ∨ P₄) ↔ ((P₁ ∨ Q₁ ∨ K ∨ Q₂ ∨ P₄) ∧ ¬(Q₁ ∨ Q₂)) ∨ (N₁ ∨ N₂) := by
  tauto

/-- A link from the last entry of a list to a given index. -/
private theorem mem_link_getLast? {n : ℕ} {B : List (Fin n)} {x : Fin n} {k : Fin n × Fin n}
    (hk : k ∈ link B.getLast? (some x)) : ∃ a ∈ B, k = pairKey a x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_link.mp hk
  simp only [Option.mem_def, Option.some.injEq] at hb
  exact ⟨a, List.mem_of_getLast? ha, by rw [hb]⟩

/-- A link from a given index to the first entry of a list. -/
private theorem mem_link_head? {n : ℕ} {A : List (Fin n)} {x : Fin n} {k : Fin n × Fin n}
    (hk : k ∈ link (some x) A.head?) : ∃ b ∈ A, k = pairKey x b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_link.mp hk
  simp only [Option.mem_def, Option.some.injEq] at ha
  exact ⟨b, List.mem_of_head? hb, by rw [ha]⟩

private theorem mem_link_getLast?_head? {n : ℕ} {B A : List (Fin n)} {k : Fin n × Fin n}
    (hk : k ∈ link B.getLast? A.head?) : ∃ a ∈ B, ∃ b ∈ A, k = pairKey a b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_link.mp hk
  exact ⟨a, List.mem_of_getLast? ha, b, List.mem_of_head? hb, rfl⟩

private theorem patchSpec_start {n : ℕ} {B A : List (Fin n)} {i : Fin n} (hnd : (B ++ A).Nodup)
    (hi : i ∉ B ++ A) :
    PatchSpec (B ++ A) ⟨B ++ i :: A, link B.getLast? A.head?,
      link B.getLast? (some i) ++ link (some i) A.head?⟩ := by
  have hdis := (List.nodup_append.mp hnd).2.2
  refine ⟨List.nodup_middle.mpr (List.nodup_cons.mpr ⟨hi, hnd⟩), fun k => ?_, ?_, ?_⟩
  · have hB : k ∈ adjacentKeys B → k ∉ link B.getLast? A.head? := by
      intro hk hk'
      obtain ⟨a, -, b, hb, rfl⟩ := mem_link_getLast?_head? hk'
      exact hdis b (mem_of_pairKey_mem_adjacentKeys hk).2 b hb rfl
    have hA : k ∈ adjacentKeys A → k ∉ link B.getLast? A.head? := by
      intro hk hk'
      obtain ⟨a, ha, b, -, rfl⟩ := mem_link_getLast?_head? hk'
      exact hdis a ha a (mem_of_pairKey_mem_adjacentKeys hk).1 rfl
    change k ∈ adjacentKeys (B ++ i :: A) ↔
      (k ∈ adjacentKeys (B ++ A) ∧ k ∉ link B.getLast? A.head?) ∨
        k ∈ link B.getLast? (some i) ++ link (some i) A.head?
    rw [mem_adjacentKeys_append, mem_adjacentKeys_cons, mem_adjacentKeys_append, List.mem_append,
      List.head?_cons]
    exact start_logic hB hA
  · intro k hk hold
    exfalso
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨a, -, rfl⟩ := mem_link_getLast? hk
      exact hi (mem_of_pairKey_mem_adjacentKeys hold).2
    · obtain ⟨b, -, rfl⟩ := mem_link_head? hk
      exact hi (mem_of_pairKey_mem_adjacentKeys hold).1
  · refine List.nodup_append.mpr ⟨link_nodup _ _, link_nodup _ _, ?_⟩
    intro k hk k' hk' hkk
    subst hkk
    obtain ⟨a, ha, rfl⟩ := mem_link_getLast? hk
    obtain ⟨b, hb, hab⟩ := mem_link_head? hk'
    rcases mem_of_pairKey_eq hab with h | h
    · exact hi (h ▸ List.mem_append_left _ ha)
    · exact hdis a ha b hb h

private theorem patchSpec_finish {n : ℕ} {B A : List (Fin n)} {i : Fin n}
    (hnd : (B ++ i :: A).Nodup) :
    PatchSpec (B ++ i :: A) ⟨B ++ A, link B.getLast? (some i) ++ link (some i) A.head?,
      link B.getLast? A.head?⟩ := by
  obtain ⟨hi, hnd'⟩ := List.nodup_cons.mp (List.nodup_middle.mp hnd)
  have hdis := (List.nodup_append.mp hnd').2.2
  have hiB : i ∉ B := fun h => hi (List.mem_append_left _ h)
  have hiA : i ∉ A := fun h => hi (List.mem_append_right _ h)
  refine ⟨hnd', fun k => ?_, ?_, link_nodup _ _⟩
  · have hB : k ∈ adjacentKeys B →
        k ∉ link B.getLast? (some i) ∧ k ∉ link (some i) A.head? := by
      intro hk
      constructor <;> intro hk'
      · obtain ⟨a, -, rfl⟩ := mem_link_getLast? hk'
        exact hiB (mem_of_pairKey_mem_adjacentKeys hk).2
      · obtain ⟨b, -, rfl⟩ := mem_link_head? hk'
        exact hiB (mem_of_pairKey_mem_adjacentKeys hk).1
    have hA : k ∈ adjacentKeys A →
        k ∉ link B.getLast? (some i) ∧ k ∉ link (some i) A.head? := by
      intro hk
      constructor <;> intro hk'
      · obtain ⟨a, -, rfl⟩ := mem_link_getLast? hk'
        exact hiA (mem_of_pairKey_mem_adjacentKeys hk).2
      · obtain ⟨b, -, rfl⟩ := mem_link_head? hk'
        exact hiA (mem_of_pairKey_mem_adjacentKeys hk).1
    change k ∈ adjacentKeys (B ++ A) ↔
      (k ∈ adjacentKeys (B ++ i :: A) ∧
          k ∉ link B.getLast? (some i) ++ link (some i) A.head?) ∨
        k ∈ link B.getLast? A.head?
    rw [mem_adjacentKeys_append, mem_adjacentKeys_append, mem_adjacentKeys_cons, List.mem_append,
      List.head?_cons]
    exact finish_logic hB hA
  · intro k hk hold
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_link_getLast?_head? hk
    rw [mem_adjacentKeys_append, mem_adjacentKeys_cons, List.head?_cons] at hold
    rcases hold with h | h | h | h
    · exact absurd rfl (hdis b (mem_of_pairKey_mem_adjacentKeys h).2 b hb)
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
    · exact absurd rfl (hdis a ha a (mem_of_pairKey_mem_adjacentKeys h).1)

private theorem patchSpec_crossing {n : ℕ} {B A : List (Fin n)} {u v : Fin n}
    (hnd : (B ++ u :: v :: A).Nodup) :
    PatchSpec (B ++ u :: v :: A) ⟨B ++ v :: u :: A,
      link B.getLast? (some u) ++ link (some v) A.head?,
      link B.getLast? (some v) ++ link (some u) A.head?⟩ := by
  obtain ⟨hu, hnd₁⟩ := List.nodup_cons.mp (List.nodup_middle.mp hnd)
  obtain ⟨hv, hnd₂⟩ := List.nodup_cons.mp (List.nodup_middle.mp hnd₁)
  have hdis := (List.nodup_append.mp hnd₂).2.2
  have huv : u ≠ v := fun h => hu (by simp [h])
  have huB : u ∉ B := fun h => hu (by simp [h])
  have huA : u ∉ A := fun h => hu (by simp [h])
  have hvB : v ∉ B := fun h => hv (List.mem_append_left _ h)
  have hvA : v ∉ A := fun h => hv (List.mem_append_right _ h)
  have hperm : (B ++ v :: u :: A).Perm (B ++ u :: v :: A) :=
    List.Perm.append_left B (List.Perm.swap u v A)
  have hold (k : Fin n × Fin n) : k ∈ adjacentKeys (B ++ u :: v :: A) ↔
      k ∈ adjacentKeys B ∨ k ∈ link B.getLast? (some u) ∨ k = pairKey u v ∨
        k ∈ link (some v) A.head? ∨ k ∈ adjacentKeys A := by
    rw [mem_adjacentKeys_append, mem_adjacentKeys_cons, mem_adjacentKeys_cons, List.head?_cons,
      List.head?_cons, link_some_some, List.mem_singleton]
  refine ⟨hperm.nodup_iff.mpr hnd, fun k => ?_, ?_, ?_⟩
  · have hnew : k ∈ adjacentKeys (B ++ v :: u :: A) ↔
        k ∈ adjacentKeys B ∨ k ∈ link B.getLast? (some v) ∨ k = pairKey u v ∨
          k ∈ link (some u) A.head? ∨ k ∈ adjacentKeys A := by
      rw [mem_adjacentKeys_append, mem_adjacentKeys_cons, mem_adjacentKeys_cons, List.head?_cons,
        List.head?_cons, link_some_some, List.mem_singleton, pairKey_comm v u]
    have h1 : k ∈ adjacentKeys B → k ∉ link B.getLast? (some u) ∧ k ∉ link (some v) A.head? := by
      intro hk
      constructor <;> intro hk'
      · obtain ⟨a, -, rfl⟩ := mem_link_getLast? hk'
        exact huB (mem_of_pairKey_mem_adjacentKeys hk).2
      · obtain ⟨b, -, rfl⟩ := mem_link_head? hk'
        exact hvB (mem_of_pairKey_mem_adjacentKeys hk).1
    have h2 : k ∈ adjacentKeys A → k ∉ link B.getLast? (some u) ∧ k ∉ link (some v) A.head? := by
      intro hk
      constructor <;> intro hk'
      · obtain ⟨a, -, rfl⟩ := mem_link_getLast? hk'
        exact huA (mem_of_pairKey_mem_adjacentKeys hk).2
      · obtain ⟨b, -, rfl⟩ := mem_link_head? hk'
        exact hvA (mem_of_pairKey_mem_adjacentKeys hk).1
    have h3 : k = pairKey u v → k ∉ link B.getLast? (some u) ∧ k ∉ link (some v) A.head? := by
      rintro rfl
      constructor <;> intro hk'
      · obtain ⟨a, ha, hka⟩ := mem_link_getLast? hk'
        rw [pairKey_comm] at hka
        rcases mem_of_pairKey_eq hka with h | h
        · exact hvB (h ▸ ha)
        · exact huv h.symm
      · obtain ⟨b, hb, hkb⟩ := mem_link_head? hk'
        rcases mem_of_pairKey_eq hkb with h | h
        · exact huv h
        · exact huA (h ▸ hb)
    change k ∈ adjacentKeys (B ++ v :: u :: A) ↔
      (k ∈ adjacentKeys (B ++ u :: v :: A) ∧
          k ∉ link B.getLast? (some u) ++ link (some v) A.head?) ∨
        k ∈ link B.getLast? (some v) ++ link (some u) A.head?
    rw [hnew, hold, List.mem_append, List.mem_append]
    exact crossing_logic h1 h2 h3
  · intro k hk hk'
    rw [hold] at hk'
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨a, ha, rfl⟩ := mem_link_getLast? hk
      rcases hk' with h | h | h | h | h
      · exact absurd (mem_of_pairKey_mem_adjacentKeys h).2 hvB
      · exact List.mem_append_left _ h
      · rcases mem_of_pairKey_eq h with h' | h'
        · exact absurd (h' ▸ ha) huB
        · exact absurd (h' ▸ ha) hvB
      · exact List.mem_append_right _ h
      · exact absurd (mem_of_pairKey_mem_adjacentKeys h).2 hvA
    · obtain ⟨b, hb, rfl⟩ := mem_link_head? hk
      rcases hk' with h | h | h | h | h
      · exact absurd (mem_of_pairKey_mem_adjacentKeys h).1 huB
      · exact List.mem_append_left _ h
      · rw [pairKey_comm] at h
        rcases mem_of_pairKey_eq h with h' | h'
        · exact absurd (h' ▸ hb) huA
        · exact absurd (h' ▸ hb) hvA
      · exact List.mem_append_right _ h
      · exact absurd (mem_of_pairKey_mem_adjacentKeys h).1 huA
  · refine List.nodup_append.mpr ⟨link_nodup _ _, link_nodup _ _, ?_⟩
    intro k hk k' hk' hkk
    subst hkk
    obtain ⟨a, ha, rfl⟩ := mem_link_getLast? hk
    obtain ⟨b, hb, hab⟩ := mem_link_head? hk'
    rcases mem_of_pairKey_eq hab with h | h
    · exact huB (h ▸ ha)
    · exact hdis a ha b hb h

private theorem dropWhile_ne_eq {n : ℕ} {L : List (Fin n)} {i : Fin n} (hi : i ∈ L) :
    ∃ A, L.dropWhile (· != i) = i :: A :=
  ⟨_, (List.append_cancel_left ((takeWhile_append_cons_tail_dropWhile hi).trans
    (List.takeWhile_append_dropWhile (p := (· != i)) (l := L)).symm)).symm⟩

private theorem statusPatch_finish {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    {L B A : List (Fin n)} {i : Fin n} (hB : L.takeWhile (· != i) = B)
    (hA : L.dropWhile (· != i) = i :: A) :
    statusPatch S L (.finish i) = some ⟨B ++ A, link B.getLast? (some i) ++ link (some i) A.head?,
      link B.getLast? A.head?⟩ := by
  simp only [statusPatch, hA, hB]

private theorem statusPatch_crossing {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    {B A : List (Fin n)} {u v : Fin n} (z : ℝ × ℝ) (hnd : (B ++ u :: v :: A).Nodup) :
    statusPatch S (B ++ u :: v :: A) (.crossing (pairKey u v) z) =
      some ⟨B ++ v :: u :: A, link B.getLast? (some u) ++ link (some v) A.head?,
        link B.getLast? (some v) ++ link (some u) A.head?⟩ := by
  obtain ⟨hu, hnd₁⟩ := List.nodup_cons.mp (List.nodup_middle.mp hnd)
  obtain ⟨hv, -⟩ := List.nodup_cons.mp (List.nodup_middle.mp hnd₁)
  have hB : ∀ k ∈ B, (k != (pairKey u v).1 && k != (pairKey u v).2) = true := by
    intro k hk
    have hku : k ≠ u := fun h => hu (by simp [← h, hk])
    have hkv : k ≠ v := fun h => hv (by simp [← h, hk])
    have h1 : k ≠ min u v := by rcases min_choice u v with h | h <;> rw [h] <;> assumption
    have h2 : k ≠ max u v := by rcases max_choice u v with h | h <;> rw [h] <;> assumption
    simp [pairKey, h1, h2]
  have hu' : ¬(u != (pairKey u v).1 && u != (pairKey u v).2) = true := by
    rcases le_total u v with h | h
    · simp [pairKey, min_eq_left h]
    · simp [pairKey, max_eq_left h]
  have htake : (B ++ u :: v :: A).takeWhile
      (fun k => k != (pairKey u v).1 && k != (pairKey u v).2) = B := by
    rw [List.takeWhile_append_of_pos hB,
      List.takeWhile_cons_of_neg (p := fun k => k != (pairKey u v).1 && k != (pairKey u v).2) hu',
      List.append_nil]
  have hdrop : (B ++ u :: v :: A).dropWhile
      (fun k => k != (pairKey u v).1 && k != (pairKey u v).2) = u :: v :: A := by
    rw [List.dropWhile_append_of_pos hB,
      List.dropWhile_cons_of_neg (p := fun k => k != (pairKey u v).1 && k != (pairKey u v).2) hu']
  simp [statusPatch, htake, hdrop]

/-! ### The interpreter -/

/-- The point reported by an event, if any. -/
@[expose] public def reportOf {n : ℕ} : Event ℝ n → Option (ℝ × ℝ)
  | .crossing _ z => some z
  | _ => none

@[simp] private theorem reportOf_start {n : ℕ} (i : Fin n) :
    reportOf (.start i : Event ℝ n) = none := rfl

@[simp] private theorem reportOf_finish {n : ℕ} (i : Fin n) :
    reportOf (.finish i : Event ℝ n) = none := rfl

@[simp] private theorem reportOf_crossing {n : ℕ} (ij : Fin n × Fin n) (z : ℝ × ℝ) :
    reportOf (.crossing ij z : Event ℝ n) = some z := rfl

private theorem isEmpty_of_extractNext {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    {q : List (Event ℝ n)} {p : Event ℝ n × List (Event ℝ n)} (h : extractNext S q = some p) :
    q.isEmpty = false := by
  cases q with
  | nil => simp [extractNext] at h
  | cons => rfl

private theorem step_eq {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {s : State ℝ n}
    {e : Event ℝ n} {rest : List (Event ℝ n)} {patch : Patch n}
    (hex : extractNext S s.queue = some (e, rest)) (hp : statusPatch S s.status e = some patch) :
    step S s = some (⟨patch.status, updateQueue S (eventX S e) patch rest⟩, reportOf e) := by
  cases e <;> simp [step, hex, hp, reportOf]

private theorem schedule_eq_some {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) {x : ℝ}
    {k : Fin n × Fin n} {a : Event ℝ n} :
    schedule S x k = some a ↔
      ∃ z, crossingPoint S k.1 k.2 = some z ∧ x < z.1 ∧ a = .crossing k z := by
  unfold schedule
  cases hcp : crossingPoint S k.1 k.2 with
  | none => simp
  | some z => by_cases hx : x < z.1 <;> simp [hx, eq_comm]

private theorem pendingEndpoints_updateQueue {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (x : ℝ)
    (patch : Patch n) (rest : List (Event ℝ n)) :
    pendingEndpoints (updateQueue S x patch rest) = pendingEndpoints rest := by
  unfold pendingEndpoints updateQueue
  rw [List.filter_append, List.filter_filter]
  have h1 : (patch.added.filterMap (schedule S x)).filter (fun e => e.crossingKey.isNone) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp ha
    obtain ⟨z, -, -, rfl⟩ := (schedule_eq_some S).mp hk
    simp [Event.crossingKey]
  rw [h1, List.append_nil]
  congr 1
  funext e
  cases e <;> simp [keepEvent, Event.crossingKey]

private theorem exec_runFuel {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {s : State ℝ n}
    {events : List (Event ℝ n)} {edits : ℕ} (hx : Execution S s events edits) :
    ∀ (fuel : ℕ) (acc : List (ℝ × ℝ)), events.length ≤ fuel →
      runFuel S (fun xs z => z :: xs) fuel s acc =
        some ((events.filterMap reportOf).reverse ++ acc) := by
  induction hx with
  | done hempty =>
    intro fuel acc _
    cases fuel <;> simp [runFuel, hempty]
  | @next s e rest patch events edits hext hupd hlater ih =>
    intro fuel acc hfuel
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      simp only [runFuel, isEmpty_of_extractNext hext, Bool.false_eq_true, ite_false,
        step_eq hext hupd, Option.bind_some]
      rw [ih fuel _ (by simp at hfuel; omega)]
      cases e <;> simp [List.filterMap_cons]

private theorem count_cons {n : ℕ} (e : Event ℝ n) (l m : List (Event ℝ n)) :
    (List.filter (fun e => e.crossingKey.isNone) (e :: l)).length +
        (List.filterMap reportOf (e :: m)).length =
      (List.filter (fun e => e.crossingKey.isNone) l).length +
        (List.filterMap reportOf m).length + 1 := by
  cases e with
  | start i =>
    rw [List.filter_cons_of_pos rfl, List.filterMap_cons_none rfl, List.length_cons]
    omega
  | finish i =>
    rw [List.filter_cons_of_pos rfl, List.filterMap_cons_none rfl, List.length_cons]
    omega
  | crossing ij z =>
    rw [List.filter_cons_of_neg (by simp [Event.crossingKey]),
      List.filterMap_cons_some (f := reportOf) rfl, List.length_cons]
    omega

private theorem exec_length {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {s : State ℝ n}
    {events : List (Event ℝ n)} {edits : ℕ} (hx : Execution S s events edits) :
    events.length = (pendingEndpoints s.queue).length + (events.filterMap reportOf).length := by
  induction hx with
  | done hempty => simp [hempty, pendingEndpoints]
  | @next s e rest patch events edits hext hupd hlater ih =>
    rw [pendingEndpoints_updateQueue] at ih
    have hlen := ((extractNext_spec _ hext).1.filter (fun e => e.crossingKey.isNone)).length_eq
    unfold pendingEndpoints at ih hlen ⊢
    rw [← hlen, List.length_cons, ih, count_cons]

/-! ### Segments in general position -/

private theorem left_eq_or {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin n) :
    left S k = (S k).1 ∨ left S k = (S k).2 := by
  unfold left
  split_ifs <;> simp

private theorem right_eq_or {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin n) :
    right S k = (S k).1 ∨ right S k = (S k).2 := by
  unfold right
  split_ifs <;> simp

private theorem fst_eq_or {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin n) :
    (S k).1 = left S k ∨ (S k).1 = right S k := by
  unfold left right
  split_ifs <;> simp

private theorem snd_eq_or {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin n) :
    (S k).2 = left S k ∨ (S k).2 = right S k := by
  unfold left right
  split_ifs <;> simp

private theorem left_mem_seg {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin n) :
    left S k ∈ segment ℝ (S k).1 (S k).2 := by
  rw [← segment_left_right (S := S) k]
  exact left_mem_segment ℝ _ _

private theorem right_mem_seg {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin n) :
    right S k ∈ segment ℝ (S k).1 (S k).2 := by
  rw [← segment_left_right (S := S) k]
  exact right_mem_segment ℝ _ _

private theorem left_mem_events {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin n) :
    left S k ∈ segmentSweepEvents S :=
  mem_segmentSweepEvents_iff.mpr (Or.inl ⟨k, left_eq_or S k⟩)

private theorem right_mem_events {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin n) :
    right S k ∈ segmentSweepEvents S :=
  mem_segmentSweepEvents_iff.mpr (Or.inl ⟨k, right_eq_or S k⟩)

private theorem left_notMem {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {k j : Fin n} (hkj : k ≠ j) : left S k ∉ segment ℝ (S j).1 (S j).2 := by
  rcases left_eq_or S k with he | he <;> rw [he]
  · exact (h.endpoints hkj).1
  · exact (h.endpoints hkj).2

private theorem right_notMem {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {k j : Fin n} (hkj : k ≠ j) : right S k ∉ segment ℝ (S j).1 (S j).2 := by
  rcases right_eq_or S k with he | he <;> rw [he]
  · exact (h.endpoints hkj).1
  · exact (h.endpoints hkj).2

private theorem left_lt_right {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    (k : Fin n) : (left S k).1 < (right S k).1 :=
  left_fst_lt (h.nonvertical k)

private theorem left_inj {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {k j : Fin n} (hkj : left S k = left S j) : k = j := by
  by_contra hne
  exact left_notMem h hne (hkj ▸ left_mem_seg S j)

private theorem right_inj {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {k j : Fin n} (hkj : right S k = right S j) : k = j := by
  by_contra hne
  exact right_notMem h hne (hkj ▸ right_mem_seg S j)

private theorem left_ne_right {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    (k j : Fin n) : left S k ≠ right S j := by
  intro hkj
  by_cases hne : k = j
  · subst hne
    exact (left_lt_right h k).ne (congrArg Prod.fst hkj)
  · exact left_notMem h hne (hkj ▸ right_mem_seg S j)

private theorem mem_seg {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    (k : Fin n) (z : ℝ × ℝ) :
    z ∈ segment ℝ (S k).1 (S k).2 ↔
      (left S k).1 ≤ z.1 ∧ z.1 ≤ (right S k).1 ∧ z.2 = height S k z.1 := by
  rw [← segment_left_right (S := S) k]
  exact mem_segment_iff_lineY (left_lt_right h k)

private theorem height_left {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (k : Fin n) :
    height S k (left S k).1 = (left S k).2 :=
  lineY_left _ _

private theorem height_right {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    (k : Fin n) : height S k (right S k).1 = (right S k).2 := by
  have hne : (right S k).1 - (left S k).1 ≠ 0 := sub_ne_zero.mpr (left_lt_right h k).ne'
  unfold height lineY
  field_simp
  ring

/-- A point common to two distinct input segments. -/
private def Crossed {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2

private theorem Crossed.mem_events {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : Crossed S p) : p ∈ segmentSweepEvents S :=
  mem_segmentSweepEvents_iff.mpr (Or.inr hp)

private theorem not_crossed_left {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    (k : Fin n) : ¬Crossed S (left S k) := by
  rintro ⟨i, j, hij, hi, hj⟩
  by_cases hki : k = i
  · subst hki
    exact left_notMem h hij hj
  · exact left_notMem h hki hi

private theorem not_crossed_right {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    (k : Fin n) : ¬Crossed S (right S k) := by
  rintro ⟨i, j, hij, hi, hj⟩
  by_cases hki : k = i
  · subst hki
    exact right_notMem h hij hj
  · exact right_notMem h hki hi

private theorem no_triple {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {p : ℝ × ℝ}
    (ha : p ∈ segment ℝ (S a).1 (S a).2) (hb : p ∈ segment ℝ (S b).1 (S b).2)
    (hc : p ∈ segment ℝ (S c).1 (S c).2) : False :=
  (Set.eq_empty_iff_forall_notMem.mp (h.noTriple hab hbc hac)) p ⟨⟨ha, hb⟩, hc⟩

/-- Under general position every common point of two distinct segments is the computed proper
crossing of the pair. -/
private theorem crossingPoint_of_mem {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : GeneralPosition S) {i j : Fin n} (hij : i ≠ j) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2) :
    crossingPoint S i j = some p := by
  obtain ⟨hli, hri, hyi⟩ := (mem_seg h i p).mp hp.1
  obtain ⟨hlj, hrj, hyj⟩ := (mem_seg h j p).mp hp.2
  have strict {a b : Fin n} (hab : a ≠ b) (ha : p ∈ segment ℝ (S a).1 (S a).2)
      (hb : p ∈ segment ℝ (S b).1 (S b).2) : (left S a).1 < p.1 ∧ p.1 < (right S a).1 := by
    obtain ⟨hl, hr, hy⟩ := (mem_seg h a p).mp ha
    refine ⟨lt_of_le_of_ne hl fun he => ?_, lt_of_le_of_ne hr fun he => ?_⟩
    · have hpe : p = left S a := Prod.ext he.symm (by rw [hy, ← he, height_left])
      exact left_notMem h hab (hpe ▸ hb)
    · have hpe : p = right S a := Prod.ext he (by rw [hy, he, height_right h])
      exact right_notMem h hab (hpe ▸ hb)
  obtain ⟨hli', hri'⟩ := strict hij hp.1 hp.2
  obtain ⟨hlj', hrj'⟩ := strict hij.symm hp.2 hp.1
  refine (crossingPoint_eq_some_iff S).mpr ⟨fun hs => ?_, ⟨hli', hri', hlj', hrj'⟩, hyi, hyj⟩
  have heq (t : ℝ) : height S i t = height S j t := by
    have ei : height S i t - height S i p.1 = (t - p.1) * slope S i :=
      lineY_sub (left S i) (right S i) t p.1
    have ej : height S j t - height S j p.1 = (t - p.1) * slope S j :=
      lineY_sub (left S j) (right S j) t p.1
    rw [hs] at ei
    linarith
  rcases le_total (left S i).1 (left S j).1 with hle | hle
  · exact left_notMem h hij.symm
      ((mem_seg h i _).mpr ⟨hle, hlj.trans hri, by rw [heq, height_left]⟩)
  · exact left_notMem h hij ((mem_seg h j _).mpr ⟨hle, hli.trans hrj, by rw [← heq, height_left]⟩)

private theorem crossingPoint_pairKey {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : GeneralPosition S) {u v : Fin n} (huv : u ≠ v) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (S u).1 (S u).2 ∩ segment ℝ (S v).1 (S v).2) :
    crossingPoint S (pairKey u v).1 (pairKey u v).2 = some p := by
  rcases le_total u v with h' | h'
  · simp only [pairKey, min_eq_left h', max_eq_right h']
    exact crossingPoint_of_mem h huv hp
  · simp only [pairKey, min_eq_right h', max_eq_left h']
    exact crossingPoint_of_mem h huv.symm ⟨hp.2, hp.1⟩

private theorem ne_of_crossingPoint {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {i j : Fin n}
    {z : ℝ × ℝ} (hz : crossingPoint S i j = some z) : i ≠ j := by
  rintro rfl
  exact ((crossingPoint_eq_some_iff S).mp hz).1 rfl

private theorem crossed_of_crossingPoint {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {i j : Fin n}
    {z : ℝ × ℝ} (hz : crossingPoint S i j = some z) : Crossed S z :=
  ⟨i, j, ne_of_crossingPoint hz, crossingPoint_sound S hz⟩

private theorem events_finite {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S) :
    (segmentSweepEvents S).Finite :=
  segmentSweepEvents_finite (left_lt_right h) h.endpoints

/-- Two segments keep their vertical order on an interval where they have no common point. -/
private theorem height_lt_of_noCross {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : GeneralPosition S) {u v : Fin n} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hu₁ : (left S u).1 ≤ t₁) (hu₂ : t₂ ≤ (right S u).1) (hv₁ : (left S v).1 ≤ t₁)
    (hv₂ : t₂ ≤ (right S v).1) (hlt : height S u t₁ < height S v t₁)
    (hno : ∀ z ∈ segment ℝ (S u).1 (S u).2 ∩ segment ℝ (S v).1 (S v).2, z.1 ≤ t₁ ∨ t₂ < z.1) :
    height S u t₂ < height S v t₂ := by
  by_contra hge
  obtain ⟨z, ⟨hzu, hzv⟩, hz1, hz2, -⟩ := exists_mem_inter_of_cross (left_lt_right h u)
    (left_lt_right h v) ht hu₁ hu₂ hv₁ hv₂ hlt (not_lt.mp hge)
  rw [segment_left_right] at hzu hzv
  rcases hno z ⟨hzu, hzv⟩ with h' | h' <;> linarith

/-- Two segments with a common point at `x` exchange their vertical order there. -/
private theorem height_swap {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {u v : Fin n} {t₁ x t₂ : ℝ}
    (h₁ : t₁ < x) (h₂ : x < t₂) (hx : height S u x = height S v x)
    (hlt : height S u t₁ < height S v t₁) : height S v t₂ < height S u t₂ := by
  have eu₁ : height S u t₁ - height S u x = (t₁ - x) * slope S u :=
    lineY_sub (left S u) (right S u) t₁ x
  have ev₁ : height S v t₁ - height S v x = (t₁ - x) * slope S v :=
    lineY_sub (left S v) (right S v) t₁ x
  have eu₂ : height S u t₂ - height S u x = (t₂ - x) * slope S u :=
    lineY_sub (left S u) (right S u) t₂ x
  have ev₂ : height S v t₂ - height S v x = (t₂ - x) * slope S v :=
    lineY_sub (left S v) (right S v) t₂ x
  have hD : 0 < slope S u - slope S v := by
    by_contra hD
    have : 0 ≤ (t₁ - x) * (slope S u - slope S v) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (not_lt.mp hD)
    nlinarith
  have : 0 < (t₂ - x) * (slope S u - slope S v) := mul_pos (by linarith) hD
  nlinarith

/-! ### The sweep invariant -/

/-- The point of an event. -/
private noncomputable def evPt {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) : Event ℝ n → ℝ × ℝ
  | .start i => left S i
  | .finish i => right S i
  | .crossing _ z => z

private theorem eventX_eq_evPt {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (e : Event ℝ n) :
    eventX S e = (evPt S e).1 := by
  cases e <;> rfl

/-- The reference sweep after processing every event point with abscissa at most `c`: the
status lists the active segments in increasing height just after `c`, the queue holds the
later endpoints and the later crossings of adjacent pairs, and `out` lists the earlier
intersections in increasing abscissa. -/
private structure Inv {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (c : ℝ) (s : State ℝ n)
    (out : List (ℝ × ℝ)) : Prop where
  nodup : s.status.Nodup
  mem_status : ∀ k, k ∈ s.status ↔ (left S k).1 ≤ c ∧ c < (right S k).1
  sorted : ∀ t, c < t → (∀ q ∈ segmentSweepEvents S, q.1 ≤ c ∨ t < q.1) →
    s.status.Pairwise fun u v => height S u t < height S v t
  start_mem : ∀ i, Event.start i ∈ s.queue ↔ c < (left S i).1
  finish_mem : ∀ i, Event.finish i ∈ s.queue ↔ c < (right S i).1
  crossing_mem : ∀ ij z, Event.crossing ij z ∈ s.queue ↔
    ij ∈ adjacentKeys s.status ∧ crossingPoint S ij.1 ij.2 = some z ∧ c < z.1
  queue_nodup : s.queue.Nodup
  out_sorted : out.Pairwise fun p q => p.1 < q.1
  mem_out : ∀ p, p ∈ out ↔ Crossed S p ∧ p.1 ≤ c

private theorem Inv.lt_eventX {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {c : ℝ} {s : State ℝ n}
    {out : List (ℝ × ℝ)} (hI : Inv S c s out) {e : Event ℝ n} (he : e ∈ s.queue) :
    c < eventX S e := by
  cases e with
  | start i => exact (hI.start_mem i).mp he
  | finish i => exact (hI.finish_mem i).mp he
  | crossing ij z => exact ((hI.crossing_mem ij z).mp he).2.2

private theorem Inv.evPt_mem {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {c : ℝ} {s : State ℝ n}
    {out : List (ℝ × ℝ)} (hI : Inv S c s out) {e : Event ℝ n} (he : e ∈ s.queue) :
    evPt S e ∈ segmentSweepEvents S := by
  cases e with
  | start i => exact left_mem_events S i
  | finish i => exact right_mem_events S i
  | crossing ij z => exact (crossed_of_crossingPoint ((hI.crossing_mem ij z).mp he).2.1).mem_events

/-- Distinct queued events have distinct points. -/
private theorem Inv.evPt_inj {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out) {e₁ e₂ : Event ℝ n}
    (he₁ : e₁ ∈ s.queue) (he₂ : e₂ ∈ s.queue) (heq : evPt S e₁ = evPt S e₂) : e₁ = e₂ := by
  have key (ij : Fin n × Fin n) (z : ℝ × ℝ) (he : Event.crossing ij z ∈ s.queue) :
      ij.1 < ij.2 ∧ crossingPoint S ij.1 ij.2 = some z := by
    obtain ⟨hadj, hcp, -⟩ := (hI.crossing_mem ij z).mp he
    exact ⟨lt_of_le_of_ne (fst_le_snd_of_mem_adjacentKeys hadj) (ne_of_crossingPoint hcp), hcp⟩
  cases e₁ with
  | start i =>
    cases e₂ with
    | start j => rw [left_inj h heq]
    | finish j => exact absurd heq (left_ne_right h i j)
    | crossing kl w =>
      change left S i = w at heq
      subst heq
      exact absurd (crossed_of_crossingPoint (key kl _ he₂).2) (not_crossed_left h i)
  | finish i =>
    cases e₂ with
    | start j => exact absurd heq.symm (left_ne_right h j i)
    | finish j => rw [right_inj h heq]
    | crossing kl w =>
      change right S i = w at heq
      subst heq
      exact absurd (crossed_of_crossingPoint (key kl _ he₂).2) (not_crossed_right h i)
  | crossing ij z =>
    cases e₂ with
    | start j =>
      change z = left S j at heq
      subst heq
      exact absurd (crossed_of_crossingPoint (key ij _ he₁).2) (not_crossed_left h j)
    | finish j =>
      change z = right S j at heq
      subst heq
      exact absurd (crossed_of_crossingPoint (key ij _ he₁).2) (not_crossed_right h j)
    | crossing kl w =>
      change z = w at heq
      subst heq
      obtain ⟨hlt₁, hcp₁⟩ := key ij z he₁
      obtain ⟨hlt₂, hcp₂⟩ := key kl z he₂
      have hz₁ := crossingPoint_sound S hcp₁
      have hz₂ := crossingPoint_sound S hcp₂
      have h1 : kl.1 = ij.1 ∨ kl.1 = ij.2 := by
        by_contra hc
        rw [not_or] at hc
        exact no_triple h hc.1 hlt₁.ne hc.2 hz₂.1 hz₁.1 hz₁.2
      have h2 : kl.2 = ij.1 ∨ kl.2 = ij.2 := by
        by_contra hc
        rw [not_or] at hc
        exact no_triple h hc.1 hlt₁.ne hc.2 hz₂.2 hz₁.1 hz₁.2
      have hkl : ij = kl := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [h1, h2] at hlt₂
          exact absurd hlt₂ (lt_irrefl _)
        · exact Prod.ext h1.symm h2.symm
        · rw [h1, h2] at hlt₂
          exact absurd (hlt₁.trans hlt₂) (lt_irrefl _)
        · rw [h1, h2] at hlt₂
          exact absurd hlt₂ (lt_irrefl _)
      rw [hkl]

/-- No event point lies strictly between the sweep position and the next queued event. This is
where the adjacency of crossing segments before they meet is used. -/
private theorem Inv.no_between {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out) {x : ℝ}
    (hmin : ∀ e ∈ s.queue, x ≤ eventX S e) :
    ∀ q ∈ segmentSweepEvents S, q.1 ≤ c ∨ x ≤ q.1 := by
  by_contra hcon
  simp only [not_forall, not_or, not_le] at hcon
  obtain ⟨q₀, hq₀, hcq₀, hq₀x⟩ := hcon
  obtain ⟨q, ⟨hqE, hcq, hqx⟩, hqmin⟩ :=
    Set.exists_min_image {q | q ∈ segmentSweepEvents S ∧ c < q.1 ∧ q.1 < x} Prod.fst
      ((events_finite h).subset fun q hq => hq.1) ⟨q₀, hq₀, hcq₀, hq₀x⟩
  rcases mem_segmentSweepEvents_iff.mp hqE with ⟨k, hk⟩ | ⟨u, v, huv, hquv⟩
  · have hk' : q = left S k ∨ q = right S k := by
      rcases hk with rfl | rfl
      · exact fst_eq_or S k
      · exact snd_eq_or S k
    rcases hk' with rfl | rfl
    · exact absurd (hmin _ ((hI.start_mem k).mpr hcq)) (not_le.mpr hqx)
    · exact absurd (hmin _ ((hI.finish_mem k).mpr hcq)) (not_le.mpr hqx)
  · obtain ⟨q', ⟨hq'E, hgreat, hadj⟩, -⟩ := crossing_segments_adjacent_before_meeting S
      h.nonvertical h.endpoints h.noTriple h.distinctEventX huv hquv
    have hq'q : q'.1 < q.1 := hgreat.1.2
    have hq'c : q'.1 ≤ c := by
      by_contra hlt
      have := hqmin q' ⟨hq'E, not_le.mp hlt, hq'q.trans hqx⟩
      linarith
    have hbelow (r : ℝ × ℝ) (hr : r ∈ segmentSweepEvents S) (hrq : r.1 < q.1) : r.1 ≤ c :=
      (hgreat.2 ⟨⟨r, hr, rfl⟩, hrq⟩).trans hq'c
    have hcy : c < (c + q.1) / 2 := by linarith
    have hyq : (c + q.1) / 2 < q.1 := by linarith
    obtain ⟨yu, yv, hyu, hyv, -, hbetween⟩ := hadj ((c + q.1) / 2) ⟨by linarith, hyq⟩
    have hsorted := hI.sorted ((c + q.1) / 2) hcy fun r hr => by
      by_cases hrq : r.1 < q.1
      · exact Or.inl (hbelow r hr hrq)
      · exact Or.inr (by linarith [not_lt.mp hrq])
    have hcp := crossingPoint_of_mem h huv hquv
    obtain ⟨-, ⟨hlu, hru, hlv, hrv⟩, -, -⟩ := (crossingPoint_eq_some_iff S).mp hcp
    have hu : u ∈ s.status :=
      (hI.mem_status u).mpr ⟨hbelow _ (left_mem_events S u) hlu, hcq.trans hru⟩
    have hv : v ∈ s.status :=
      (hI.mem_status v).mpr ⟨hbelow _ (left_mem_events S v) hlv, hcq.trans hrv⟩
    have hyu' : yu = height S u ((c + q.1) / 2) := ((mem_seg h u _).mp hyu).2.2
    have hyv' : yv = height S v ((c + q.1) / 2) := ((mem_seg h v _).mp hyv).2.2
    have hkey : pairKey u v ∈ adjacentKeys s.status := by
      refine pairKey_mem_adjacentKeys_of_between hsorted hu hv huv fun w hw => ?_
      show height S w ((c + q.1) / 2) ∉ Set.Ioo (min (height S u ((c + q.1) / 2))
        (height S v ((c + q.1) / 2))) (max (height S u ((c + q.1) / 2))
          (height S v ((c + q.1) / 2)))
      rw [← hyu', ← hyv']
      refine hbetween w _ ((mem_seg h w _).mpr ⟨?_, ?_, rfl⟩)
      · exact ((hI.mem_status w).mp hw).1.trans hcy.le
      · exact (hyq.trans hqx).le.trans (hmin _ ((hI.finish_mem w).mpr ((hI.mem_status w).mp hw).2))
    exact absurd (hmin _ ((hI.crossing_mem _ q).mpr ⟨hkey, crossingPoint_pairKey h huv hquv, hcq⟩))
      (not_le.mpr hqx)

private theorem keepEvent_crossing {n : ℕ} (removed : List (Fin n × Fin n))
    (ij : Fin n × Fin n) (z : ℝ × ℝ) :
    keepEvent removed (.crossing ij z : Event ℝ n) = true ↔ ij ∉ removed := by
  simp [keepEvent]

private theorem eventX_of_reportOf {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) {e : Event ℝ n}
    {p : ℝ × ℝ} (hp : reportOf e = some p) : eventX S e = p.1 := by
  cases e with
  | start i => simp at hp
  | finish i => simp at hp
  | crossing ij z =>
    simp only [reportOf_crossing, Option.some.injEq] at hp
    subst hp
    rfl

private theorem reportOf_of_crossed {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : GeneralPosition S) {e : Event ℝ n} (hp : Crossed S (evPt S e)) :
    reportOf e = some (evPt S e) := by
  cases e with
  | start i => exact absurd hp (not_crossed_left h i)
  | finish i => exact absurd hp (not_crossed_right h i)
  | crossing ij z => rfl

/-- The invariant passes to the next position, given the effect of the status patch. -/
private theorem Inv.of_patch {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out) {e : Event ℝ n}
    {rest : List (Event ℝ n)} {patch : Patch n} (hex : extractNext S s.queue = some (e, rest))
    (hgap : ∀ q ∈ segmentSweepEvents S, q.1 ≤ c ∨ eventX S e ≤ q.1)
    (hpt : ∀ q ∈ segmentSweepEvents S, q.1 = eventX S e → q = evPt S e)
    (hspec : PatchSpec s.status patch)
    (hmem : ∀ k, k ∈ patch.status ↔ (left S k).1 ≤ eventX S e ∧ eventX S e < (right S k).1)
    (hsorted : ∀ t, eventX S e < t →
      (∀ q ∈ segmentSweepEvents S, q.1 ≤ eventX S e ∨ t < q.1) →
      patch.status.Pairwise fun u v => height S u t < height S v t) :
    Inv S (eventX S e) ⟨patch.status, updateQueue S (eventX S e) patch rest⟩
      (out ++ (reportOf e).toList) := by
  obtain ⟨hperm, hmin⟩ := extractNext_spec S hex
  have hnd : (e :: rest).Nodup := hperm.nodup_iff.mpr hI.queue_nodup
  have he : e ∈ s.queue := hperm.subset (List.mem_cons_self ..)
  have hrest (a : Event ℝ n) : a ∈ rest ↔ a ∈ s.queue ∧ a ≠ e := by
    rw [← hperm.mem_iff, List.mem_cons]
    constructor
    · intro ha
      exact ⟨Or.inr ha, fun hae => (List.nodup_cons.mp hnd).1 (hae ▸ ha)⟩
    · rintro ⟨ha | ha, hne⟩
      · exact absurd ha hne
      · exact ha
  have hcx : c < eventX S e := hI.lt_eventX he
  have hahead (a : Event ℝ n) (ha : a ∈ s.queue) : eventX S e < eventX S a ↔ a ≠ e := by
    constructor
    · rintro hlt rfl
      exact lt_irrefl _ hlt
    · intro hne
      refine lt_of_le_of_ne (hmin a ha) fun hx => hne ?_
      exact hI.evPt_inj h ha he (hpt _ (hI.evPt_mem ha) (by rw [← eventX_eq_evPt, hx]))
  have hQ (a : Event ℝ n) : a ∈ updateQueue S (eventX S e) patch rest ↔
      (a ∈ rest ∧ keepEvent patch.removed a = true) ∨
        ∃ k ∈ patch.added, schedule S (eventX S e) k = some a := by
    simp only [updateQueue, List.mem_append, List.mem_filter, List.mem_filterMap]
  have hsched (k : Fin n × Fin n) (ij : Fin n × Fin n) (z : ℝ × ℝ) :
      schedule S (eventX S e) k = some (.crossing ij z) ↔
        k = ij ∧ crossingPoint S ij.1 ij.2 = some z ∧ eventX S e < z.1 := by
    rw [schedule_eq_some]
    constructor
    · rintro ⟨z', hz', hx', he'⟩
      obtain ⟨rfl, rfl⟩ := Event.crossing.inj he'
      exact ⟨rfl, hz', hx'⟩
    · rintro ⟨rfl, hz, hx⟩
      exact ⟨z, hz, hx, rfl⟩
  have hnosched (k : Fin n × Fin n) (a : Event ℝ n) (ha : a.crossingKey = none) :
      schedule S (eventX S e) k ≠ some a := by
    intro hk
    obtain ⟨z, -, -, rfl⟩ := (schedule_eq_some S).mp hk
    simp [Event.crossingKey] at ha
  refine ⟨hspec.nodup, hmem, hsorted, fun i => ?_, fun i => ?_, fun ij z => ?_, ?_, ?_,
    fun p => ?_⟩
  · rw [hQ]
    simp only [keepEvent, and_true]
    constructor
    · rintro (ha | ⟨k, -, hk⟩)
      · obtain ⟨ha, hne⟩ := (hrest _).mp ha
        exact (hahead _ ha).mpr hne
      · exact absurd hk (hnosched k _ rfl)
    · intro hlt
      have ha := (hI.start_mem i).mpr (hcx.trans hlt)
      exact Or.inl ((hrest _).mpr ⟨ha, (hahead _ ha).mp hlt⟩)
  · rw [hQ]
    simp only [keepEvent, and_true]
    constructor
    · rintro (ha | ⟨k, -, hk⟩)
      · obtain ⟨ha, hne⟩ := (hrest _).mp ha
        exact (hahead _ ha).mpr hne
      · exact absurd hk (hnosched k _ rfl)
    · intro hlt
      have ha := (hI.finish_mem i).mpr (hcx.trans hlt)
      exact Or.inl ((hrest _).mpr ⟨ha, (hahead _ ha).mp hlt⟩)
  · rw [hQ, keepEvent_crossing, hrest, hI.crossing_mem]
    change _ ↔ ij ∈ adjacentKeys patch.status ∧ _ ∧ _
    rw [hspec.adj]
    constructor
    · rintro (⟨⟨⟨hadj, hcp, hc⟩, hne⟩, hrem⟩ | ⟨k, hk, hks⟩)
      · exact ⟨Or.inl ⟨hadj, hrem⟩, hcp, (hahead _ ((hI.crossing_mem ij z).mpr
          ⟨hadj, hcp, hc⟩)).mpr hne⟩
      · obtain ⟨rfl, hcp, hx⟩ := (hsched k ij z).mp hks
        exact ⟨Or.inr hk, hcp, hx⟩
    · rintro ⟨⟨hadj, hrem⟩ | hadd, hcp, hx⟩
      · have ha := (hI.crossing_mem ij z).mpr ⟨hadj, hcp, hcx.trans hx⟩
        exact Or.inl ⟨⟨⟨hadj, hcp, hcx.trans hx⟩, (hahead _ ha).mp hx⟩, hrem⟩
      · exact Or.inr ⟨ij, hadd, (hsched ij ij z).mpr ⟨rfl, hcp, hx⟩⟩
  · change (rest.filter (keepEvent patch.removed) ++
      patch.added.filterMap (schedule S (eventX S e))).Nodup
    refine List.nodup_append.mpr ⟨(List.nodup_cons.mp hnd).2.filter _, ?_, ?_⟩
    · refine hspec.added_nodup.filterMap fun k k' a hk hk' => ?_
      obtain ⟨z, -, -, rfl⟩ := (schedule_eq_some S).mp hk
      exact ((hsched k' k z).mp hk').1.symm
    · intro a ha b hb hab
      subst hab
      obtain ⟨k, hk, hks⟩ := List.mem_filterMap.mp hb
      obtain ⟨z, -, -, rfl⟩ := (schedule_eq_some S).mp hks
      obtain ⟨ha, hkeep⟩ := List.mem_filter.mp ha
      have hadj := ((hI.crossing_mem k z).mp ((hrest _).mp ha).1).1
      exact ((keepEvent_crossing _ k z).mp hkeep) (hspec.disj k hk hadj)
  · refine List.pairwise_append.mpr ⟨hI.out_sorted, ?_, ?_⟩
    · cases reportOf e <;> simp
    · intro p hp q hq
      rw [Option.mem_toList] at hq
      rw [← eventX_of_reportOf S hq]
      exact (((hI.mem_out p).mp hp).2).trans_lt hcx
  · rw [List.mem_append, hI.mem_out, Option.mem_toList]
    constructor
    · rintro (⟨hp, hpc⟩ | hp)
      · exact ⟨hp, hpc.trans hcx.le⟩
      · cases e with
        | start i => simp at hp
        | finish i => simp at hp
        | crossing ij z =>
          simp only [reportOf_crossing, Option.some.injEq] at hp
          subst hp
          exact ⟨crossed_of_crossingPoint ((hI.crossing_mem ij _).mp he).2.1, le_rfl⟩
    · rintro ⟨hp, hpx⟩
      by_cases hpc : p.1 ≤ c
      · exact Or.inl ⟨hp, hpc⟩
      · have hpx' : p.1 = eventX S e :=
          le_antisymm hpx ((hgap p hp.mem_events).resolve_left hpc)
        have hpe := hpt p hp.mem_events hpx'
        subst hpe
        exact Or.inr (reportOf_of_crossed h hp)

/-! ### One step of the sweep -/

/-- Facts about the event `e` extracted from a state satisfying the invariant at `c`. -/
private structure NextEvent {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (c : ℝ) (s : State ℝ n)
    (e : Event ℝ n) : Prop where
  mem : e ∈ s.queue
  lt : c < eventX S e
  gap : ∀ q ∈ segmentSweepEvents S, q.1 ≤ c ∨ eventX S e ≤ q.1
  eq_evPt : ∀ q ∈ segmentSweepEvents S, q.1 = eventX S e → q = evPt S e
  left_le : ∀ k, (left S k).1 ≤ eventX S e ↔ (left S k).1 ≤ c ∨ e = .start k
  lt_right : ∀ k, eventX S e < (right S k).1 ↔ c < (right S k).1 ∧ e ≠ .finish k

private theorem Inv.nextEvent {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out) {e : Event ℝ n}
    (he : e ∈ s.queue) (hmin : ∀ e' ∈ s.queue, eventX S e ≤ eventX S e') : NextEvent S c s e := by
  have hcx : c < eventX S e := hI.lt_eventX he
  have hpt : ∀ q ∈ segmentSweepEvents S, q.1 = eventX S e → q = evPt S e :=
    fun q hq hqx => h.distinctEventX hq (hI.evPt_mem he) (by rw [hqx, eventX_eq_evPt])
  have hat (a : Event ℝ n) (ha : a ∈ s.queue) (hax : eventX S a = eventX S e) : a = e :=
    hI.evPt_inj h ha he (hpt _ (hI.evPt_mem ha) (by rw [← eventX_eq_evPt, hax]))
  refine ⟨he, hcx, hI.no_between h hmin, hpt, fun k => ?_, fun k => ?_⟩
  · constructor
    · intro hle
      by_cases hc : (left S k).1 ≤ c
      · exact Or.inl hc
      · have hk := (hI.start_mem k).mpr (not_le.mp hc)
        exact Or.inr (hat _ hk (le_antisymm hle (hmin _ hk))).symm
    · rintro (hc | rfl)
      · exact hc.trans hcx.le
      · exact le_rfl
  · constructor
    · intro hlt
      refine ⟨hcx.trans hlt, ?_⟩
      rintro rfl
      exact lt_irrefl _ hlt
    · rintro ⟨hc, hne⟩
      have hk := (hI.finish_mem k).mpr hc
      exact lt_of_le_of_ne (hmin _ hk) fun hx => hne (hat _ hk hx.symm).symm

private theorem NextEvent.sorted_mid {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {c : ℝ}
    {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out) {e : Event ℝ n}
    (hN : NextEvent S c s e) :
    s.status.Pairwise fun u v =>
      height S u ((c + eventX S e) / 2) < height S v ((c + eventX S e) / 2) := by
  have := hN.lt
  exact hI.sorted _ (by linarith) fun q hq => (hN.gap q hq).imp_right fun h' => by linarith

/-- Between the middle of the last gap and a later position `t` with no event point in
`(eventX S e, t]`, the only event point is the one of `e`. -/
private theorem NextEvent.eq_of_between {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {c : ℝ}
    {s : State ℝ n} {e : Event ℝ n} (hN : NextEvent S c s e) {t : ℝ}
    (ht : ∀ q ∈ segmentSweepEvents S, q.1 ≤ eventX S e ∨ t < q.1) {q : ℝ × ℝ}
    (hq : q ∈ segmentSweepEvents S) (h1 : (c + eventX S e) / 2 < q.1) (h2 : q.1 ≤ t) :
    q = evPt S e := by
  have := hN.lt
  refine hN.eq_evPt q hq ?_
  rcases hN.gap q hq with h' | h'
  · linarith
  · rcases ht q hq with h'' | h''
    · exact le_antisymm h'' h'
    · linarith

private theorem lt_right_of_events {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {x t : ℝ}
    (ht : ∀ q ∈ segmentSweepEvents S, q.1 ≤ x ∨ t < q.1) {k : Fin n} (hk : x < (right S k).1) :
    t < (right S k).1 :=
  (ht _ (right_mem_events S k)).resolve_left (not_le.mpr hk)

/-- The status patch of `e` exists, has the expected effect on adjacencies, and yields the
sorted list of the segments active after `e`. -/
private def StepOK {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) (s : State ℝ n) (e : Event ℝ n) :
    Prop :=
  ∃ patch, statusPatch S s.status e = some patch ∧ PatchSpec s.status patch ∧
    (∀ k, k ∈ patch.status ↔ (left S k).1 ≤ eventX S e ∧ eventX S e < (right S k).1) ∧
    ∀ t, eventX S e < t → (∀ q ∈ segmentSweepEvents S, q.1 ≤ eventX S e ∨ t < q.1) →
      patch.status.Pairwise fun u v => height S u t < height S v t

private theorem NextEvent.stepOK_start {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : GeneralPosition S) {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out)
    {i : Fin n} (hN : NextEvent S c s (.start i)) : StepOK S s (.start i) := by
  obtain ⟨B, hB⟩ : ∃ B, s.status.takeWhile (fun j => below S j (left S i)) = B := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, s.status.dropWhile (fun j => below S j (left S i)) = A := ⟨_, rfl⟩
  have hBA : B ++ A = s.status := by rw [← hB, ← hA, List.takeWhile_append_dropWhile]
  have hi : i ∉ s.status := fun hi => absurd hN.lt (not_lt.mpr ((hI.mem_status i).mp hi).1)
  have hmem (k : Fin n) : k ∈ B ++ i :: A ↔
      (left S k).1 ≤ eventX S (.start i) ∧ eventX S (.start i) < (right S k).1 := by
    have hk : k ∈ B ++ i :: A ↔ k = i ∨ k ∈ s.status := by
      rw [← hBA]
      simp only [List.mem_append, List.mem_cons]
      tauto
    rw [hN.left_le k, hN.lt_right k, hk, hI.mem_status]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inr rfl, hN.lt.trans (left_lt_right h _), by simp⟩
      · exact ⟨Or.inl h1, h2, by simp⟩
    · rintro ⟨h1 | h1, h2, -⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl (Event.start.inj h1).symm
  have hright (k : Fin n) (hk : k ∈ s.status) : (left S i).1 ≤ (right S k).1 :=
    ((hN.lt_right k).mpr ⟨((hI.mem_status k).mp hk).2, by simp⟩).le
  refine ⟨⟨B ++ i :: A, link B.getLast? A.head?, link B.getLast? (some i) ++ link (some i) A.head?⟩,
    by rw [← hB, ← hA]; rfl, ?_, hmem, fun t hxt ht => ?_⟩
  · rw [← hBA]
    exact patchSpec_start (hBA ▸ hI.nodup) (hBA ▸ hi)
  have hx : eventX S (.start i) = (left S i).1 := rfl
  have hct₀ : c < (c + eventX S (.start i)) / 2 := by have := hN.lt; linarith
  have ht₀x : (c + eventX S (.start i)) / 2 < (left S i).1 := by have := hN.lt; linarith
  have hsx : s.status.Pairwise fun u v => height S u (left S i).1 < height S v (left S i).1 := by
    refine (hN.sorted_mid hI).imp_of_mem fun {u v} hu hv huv => ?_
    have hne : u ≠ v := fun he => by subst he; exact lt_irrefl _ huv
    refine height_lt_of_noCross h ht₀x (((hI.mem_status u).mp hu).1.trans hct₀.le) (hright u hu)
      (((hI.mem_status v).mp hv).1.trans hct₀.le) (hright v hv) huv fun w hw => ?_
    by_contra hcon
    rw [not_or, not_le, not_lt] at hcon
    have hwe := hN.eq_of_between (t := (left S i).1) (fun q _ => le_or_gt q.1 _)
      (Crossed.mem_events ⟨u, v, hne, hw⟩) hcon.1 hcon.2
    subst hwe
    exact left_notMem h (fun hiu : i = u => hi (hiu ▸ hu)) hw.1
  have hins : (B ++ i :: A).Pairwise fun u v =>
      height S u (left S i).1 < height S v (left S i).1 := by
    rw [← hB, ← hA]
    refine pairwise_takeWhile_append_cons_dropWhile_lt (f := fun j => height S j (left S i).1) _
      (fun j _ => ?_) hsx (fun j hj hji => ?_)
    · change below S j (left S i) = true ↔ height S j (left S i).1 < height S i (left S i).1
      rw [below_iff (left_lt_right h), height_left]
      rfl
    · change height S j (left S i).1 = height S i (left S i).1 at hji
      rw [height_left] at hji
      exact left_notMem h (fun hij : i = j => hi (hij ▸ hj))
        ((mem_seg h j _).mpr ⟨((hI.mem_status j).mp hj).1.trans hN.lt.le, hright j hj, hji.symm⟩)
  refine hins.imp_of_mem fun {u v} hu hv huv => ?_
  have hne : u ≠ v := fun he => by subst he; exact lt_irrefl _ huv
  exact height_lt_of_noCross h hxt ((hmem u).mp hu).1 (lt_right_of_events ht ((hmem u).mp hu).2).le
    ((hmem v).mp hv).1 (lt_right_of_events ht ((hmem v).mp hv).2).le huv
    fun w hw => ht w (Crossed.mem_events ⟨u, v, hne, hw⟩)

private theorem NextEvent.stepOK_finish {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : GeneralPosition S) {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out)
    {i : Fin n} (hN : NextEvent S c s (.finish i)) : StepOK S s (.finish i) := by
  have hi : i ∈ s.status := (hI.mem_status i).mpr
    ⟨((hN.left_le i).mp (left_lt_right h i).le).resolve_right (by simp), hN.lt⟩
  obtain ⟨A, hA⟩ := dropWhile_ne_eq hi
  obtain ⟨B, hB⟩ : ∃ B, s.status.takeWhile (· != i) = B := ⟨_, rfl⟩
  have hstat : B ++ i :: A = s.status := by rw [← hB, ← hA, List.takeWhile_append_dropWhile]
  have hnd : (B ++ i :: A).Nodup := hstat ▸ hI.nodup
  have hiBA : i ∉ B ++ A := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
  have hsub (k : Fin n) (hk : k ∈ B ++ A) : k ∈ s.status := by
    rw [← hstat]
    rcases List.mem_append.mp hk with hk | hk
    · exact List.mem_append_left _ hk
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
  have hmem (k : Fin n) : k ∈ B ++ A ↔
      (left S k).1 ≤ eventX S (.finish i) ∧ eventX S (.finish i) < (right S k).1 := by
    have hk : k ∈ B ++ A ↔ k ∈ s.status ∧ k ≠ i := by
      refine ⟨fun hk => ⟨hsub k hk, fun he => hiBA (he ▸ hk)⟩, fun ⟨hk, hne⟩ => ?_⟩
      rw [← hstat] at hk
      rcases List.mem_append.mp hk with hk | hk
      · exact List.mem_append_left _ hk
      · rcases List.mem_cons.mp hk with hk | hk
        · exact absurd hk hne
        · exact List.mem_append_right _ hk
    rw [hN.left_le k, hN.lt_right k, hk, hI.mem_status]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Or.inl h1, h2, fun he => h3 (Event.finish.inj he).symm⟩
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact ⟨⟨h1, h2⟩, fun he => h3 (by rw [he])⟩
      · simp at h1
  refine ⟨_, statusPatch_finish S hB hA, by rw [← hstat]; exact patchSpec_finish hnd, hmem,
    fun t hxt ht => ?_⟩
  have hct₀ : c < (c + eventX S (.finish i)) / 2 := by have := hN.lt; linarith
  have ht₀t : (c + eventX S (.finish i)) / 2 < t := by have := hN.lt; linarith
  have hsorted₀ := hN.sorted_mid hI
  rw [← hstat] at hsorted₀
  refine (hsorted₀.sublist ((List.sublist_cons_self i A).append_left B)).imp_of_mem
    fun {u v} hu hv huv => ?_
  have hne : u ≠ v := fun he => by subst he; exact lt_irrefl _ huv
  refine height_lt_of_noCross h ht₀t (((hI.mem_status u).mp (hsub u hu)).1.trans hct₀.le)
    (lt_right_of_events ht ((hmem u).mp hu).2).le
    (((hI.mem_status v).mp (hsub v hv)).1.trans hct₀.le)
    (lt_right_of_events ht ((hmem v).mp hv).2).le huv fun w hw => ?_
  by_contra hcon
  rw [not_or, not_le, not_lt] at hcon
  have hwe := hN.eq_of_between ht (Crossed.mem_events ⟨u, v, hne, hw⟩) hcon.1 hcon.2
  subst hwe
  exact right_notMem h (fun hiu : i = u => hiBA (hiu ▸ hu)) hw.1

private theorem mem_of_crossingPoint_pairKey {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    {u v : Fin n} {z : ℝ × ℝ} (hz : crossingPoint S (pairKey u v).1 (pairKey u v).2 = some z) :
    z ∈ segment ℝ (S u).1 (S u).2 ∧ z ∈ segment ℝ (S v).1 (S v).2 := by
  have h' := crossingPoint_sound S hz
  rcases le_total u v with huv | huv
  · simp only [pairKey, min_eq_left huv, max_eq_right huv] at h'
    exact h'
  · simp only [pairKey, min_eq_right huv, max_eq_left huv] at h'
    exact ⟨h'.2, h'.1⟩

/-- Exchanging two consecutive entries keeps a list sorted if every other ordered pair stays
ordered and the exchanged pair is ordered the other way. -/
private theorem pairwise_swap {α : Type*} {R R' : α → α → Prop} {B A : List α} {u v : α}
    (hnd : (B ++ u :: v :: A).Nodup) (hold : (B ++ u :: v :: A).Pairwise R)
    (htr : ∀ a ∈ B ++ u :: v :: A, ∀ b ∈ B ++ u :: v :: A, ¬(a = u ∧ b = v) → R a b → R' a b)
    (hvu : R' v u) : (B ++ v :: u :: A).Pairwise R' := by
  obtain ⟨hu, hnd₁⟩ := List.nodup_cons.mp (List.nodup_middle.mp hnd)
  obtain ⟨hv, -⟩ := List.nodup_cons.mp (List.nodup_middle.mp hnd₁)
  have huv : u ≠ v := fun h => hu (by simp [h])
  have huB : u ∉ B := fun h => hu (by simp [h])
  have huA : u ∉ A := fun h => hu (by simp [h])
  have hvA : v ∉ A := fun h => hv (List.mem_append_right _ h)
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hold ⊢
  obtain ⟨hB, ⟨huvA, hvA', hA⟩, hBr⟩ := hold
  refine ⟨hB.imp_of_mem fun {a b} ha hb hab =>
    htr a (by simp [ha]) b (by simp [hb]) (fun h' => huB (h'.1 ▸ ha)) hab, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hvu
    · exact htr v (by simp) b (by simp [hb]) (fun h' => huv h'.1.symm) (hvA' b hb)
  · intro b hb
    exact htr u (by simp) b (by simp [hb]) (fun h' => hvA (h'.2 ▸ hb))
      (huvA b (List.mem_cons_of_mem _ hb))
  · exact hA.imp_of_mem fun {a b} ha hb hab =>
      htr a (by simp [ha]) b (by simp [hb]) (fun h' => huA (h'.1 ▸ ha)) hab
  · intro a ha b hb
    have hb' : b ∈ u :: v :: A := by
      simp only [List.mem_cons] at hb ⊢
      tauto
    exact htr a (by simp [ha]) b (by simp only [List.mem_append, List.mem_cons] at hb' ⊢; tauto)
      (fun h' => huB (h'.1 ▸ ha)) (hBr a ha b hb')

private theorem NextEvent.stepOK_crossing {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : GeneralPosition S) {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out)
    {ij : Fin n × Fin n} {z : ℝ × ℝ} (hN : NextEvent S c s (.crossing ij z)) :
    StepOK S s (.crossing ij z) := by
  obtain ⟨hadj, hcp, -⟩ := (hI.crossing_mem ij z).mp hN.mem
  obtain ⟨B, u, v, A, hstat, rfl⟩ := mem_adjacentKeys.mp hadj
  have hnd : (B ++ u :: v :: A).Nodup := hstat ▸ hI.nodup
  have hperm : (B ++ v :: u :: A).Perm (B ++ u :: v :: A) :=
    List.Perm.append_left B (List.Perm.swap u v A)
  have huv : u ≠ v := fun he => by
    rw [he] at hnd
    exact (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1 (by simp)
  obtain ⟨hzu, hzv⟩ := mem_of_crossingPoint_pairKey hcp
  have hmem (k : Fin n) : k ∈ B ++ v :: u :: A ↔
      (left S k).1 ≤ eventX S (.crossing (pairKey u v) z) ∧
        eventX S (.crossing (pairKey u v) z) < (right S k).1 := by
    rw [hN.left_le k, hN.lt_right k, hperm.mem_iff, ← hstat, hI.mem_status]
    simp
  refine ⟨⟨B ++ v :: u :: A, link B.getLast? (some u) ++ link (some v) A.head?,
      link B.getLast? (some v) ++ link (some u) A.head?⟩,
    by rw [hstat]; exact statusPatch_crossing S z hnd, by rw [hstat]; exact patchSpec_crossing hnd,
    hmem, fun t hxt ht => ?_⟩
  have hx : eventX S (.crossing (pairKey u v) z) = z.1 := rfl
  have hct₀ : c < (c + eventX S (.crossing (pairKey u v) z)) / 2 := by have := hN.lt; linarith
  have ht₀x : (c + eventX S (.crossing (pairKey u v) z)) / 2 < z.1 := by
    have := hN.lt; rw [hx] at this ⊢; linarith
  have hxt' : z.1 < t := hxt
  have ht₀t : (c + eventX S (.crossing (pairKey u v) z)) / 2 < t := ht₀x.trans hxt'
  have hsorted₀ := hN.sorted_mid hI
  rw [hstat] at hsorted₀
  have huv₀ : height S u ((c + eventX S (.crossing (pairKey u v) z)) / 2) <
      height S v ((c + eventX S (.crossing (pairKey u v) z)) / 2) :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hsorted₀).2.1).1 v (List.mem_cons_self ..)
  have hux : height S u z.1 = height S v z.1 := by
    rw [← ((mem_seg h u z).mp hzu).2.2, ← ((mem_seg h v z).mp hzv).2.2]
  refine pairwise_swap hnd hsorted₀ (fun a ha b hb hab hlt => ?_)
    (height_swap ht₀x hxt' hux huv₀)
  have hne : a ≠ b := fun he => by subst he; exact lt_irrefl _ hlt
  have hba : ¬(a = v ∧ b = u) := by
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hlt huv₀
  have ha' : a ∈ s.status := hstat ▸ ha
  have hb' : b ∈ s.status := hstat ▸ hb
  have hma := (hmem a).mp (hperm.mem_iff.mpr ha)
  have hmb := (hmem b).mp (hperm.mem_iff.mpr hb)
  refine height_lt_of_noCross h ht₀t (((hI.mem_status a).mp ha').1.trans hct₀.le)
    (lt_right_of_events ht hma.2).le (((hI.mem_status b).mp hb').1.trans hct₀.le)
    (lt_right_of_events ht hmb.2).le hlt fun w hw => ?_
  by_contra hcon
  rw [not_or, not_le, not_lt] at hcon
  have hwe := hN.eq_of_between ht (Crossed.mem_events ⟨a, b, hne, hw⟩) hcon.1 hcon.2
  subst hwe
  by_cases hbuv : b = u ∨ b = v
  · have hau : a ≠ u := by
      rintro rfl
      rcases hbuv with rfl | rfl
      · exact hne rfl
      · exact hab ⟨rfl, rfl⟩
    have hav : a ≠ v := by
      rintro rfl
      rcases hbuv with rfl | rfl
      · exact hba ⟨rfl, rfl⟩
      · exact hne rfl
    exact no_triple h hau huv hav hw.1 hzu hzv
  · rw [not_or] at hbuv
    exact no_triple h hbuv.1 huv hbuv.2 hw.2 hzu hzv

/-- One step of the sweep from a state satisfying the invariant with a nonempty queue. -/
private theorem Inv.advance {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out) (hq : s.queue ≠ []) :
    ∃ e rest patch, extractNext S s.queue = some (e, rest) ∧
      statusPatch S s.status e = some patch ∧ c < eventX S e ∧
      evPt S e ∈ segmentSweepEvents S ∧
      Inv S (eventX S e) ⟨patch.status, updateQueue S (eventX S e) patch rest⟩
        (out ++ (reportOf e).toList) := by
  obtain ⟨⟨e, rest⟩, hex⟩ :=
    Option.ne_none_iff_exists'.mp fun hn => hq ((extractNext_eq_none_iff S).mp hn)
  obtain ⟨hperm, hmin⟩ := extractNext_spec S hex
  have he : e ∈ s.queue := hperm.subset (List.mem_cons_self ..)
  have hN := hI.nextEvent h he hmin
  obtain ⟨patch, hpatch, hspec, hmem, hsorted⟩ : StepOK S s e := by
    cases e with
    | start i => exact hN.stepOK_start h hI
    | finish i => exact hN.stepOK_finish h hI
    | crossing ij z => exact hN.stepOK_crossing h hI
  exact ⟨e, rest, patch, hex, hpatch, hN.lt, hI.evPt_mem he,
    hI.of_patch h hex hN.gap hN.eq_evPt hspec hmem hsorted⟩

/-! ### The whole run -/

private theorem exists_lt_left {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)) :
    ∃ c₀ : ℝ, ∀ i, c₀ < (left S i).1 := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun i => (left S i).1).bddBelow
  exact ⟨b - 1, fun i => by linarith [hb (Set.mem_range_self i)]⟩

private theorem Inv.init {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {c₀ : ℝ} (hc₀ : ∀ i, c₀ < (left S i).1) : Inv S c₀ (initial (K := ℝ) (n := n)) [] where
  nodup := List.nodup_nil
  mem_status k := by
    simp only [initial, List.not_mem_nil, false_iff, not_and, not_lt]
    intro hk
    exact absurd hk (not_le.mpr (hc₀ k))
  sorted _ _ _ := List.Pairwise.nil
  start_mem i := by simp [initial, hc₀ i]
  finish_mem i := by simp [initial, (hc₀ i).trans (left_lt_right h i)]
  crossing_mem ij z := by simp [initial, adjacentKeys]
  queue_nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange n).map fun a b hab => Event.start.inj hab,
      (List.nodup_finRange n).map fun a b hab => Event.finish.inj hab, ?_⟩
    simp
  out_sorted := List.Pairwise.nil
  mem_out p := by
    simp only [List.not_mem_nil, false_iff, not_and, not_le]
    rintro ⟨i, j, -, hi, -⟩
    exact (hc₀ i).trans_le ((mem_seg h i p).mp hi).1

private theorem filterMap_reportOf_cons {n : ℕ} (e : Event ℝ n) (l : List (Event ℝ n)) :
    (e :: l).filterMap reportOf = (reportOf e).toList ++ l.filterMap reportOf := by
  cases e <;> simp [List.filterMap_cons]

private theorem Inv.done {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out) (hq : s.queue = []) :
    ∃ events edits, Execution S s events edits ∧
      (out ++ events.filterMap reportOf).Pairwise (fun p q => p.1 < q.1) ∧
      ∀ p, p ∈ out ++ events.filterMap reportOf ↔ Crossed S p := by
  refine ⟨[], 0, Execution.done hq, by simpa using hI.out_sorted, fun p => ?_⟩
  rw [List.filterMap_nil, List.append_nil, hI.mem_out]
  refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
  obtain ⟨i, j, -, hi, -⟩ := hp
  have hr := ((mem_seg h i p).mp hi).2.1
  by_contra hc
  have := (hI.finish_mem i).mpr ((not_le.mp hc).trans_le hr)
  rw [hq] at this
  exact List.not_mem_nil this

/-- From a state satisfying the invariant, the sweep runs to completion and reports, after `out`,
the remaining intersections. -/
private theorem Inv.run {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    (N : ℕ) : ∀ (c : ℝ) (s : State ℝ n) (out : List (ℝ × ℝ)),
      {q | q ∈ segmentSweepEvents S ∧ c < q.1}.ncard ≤ N → Inv S c s out →
      ∃ events edits, Execution S s events edits ∧
        (out ++ events.filterMap reportOf).Pairwise (fun p q => p.1 < q.1) ∧
        ∀ p, p ∈ out ++ events.filterMap reportOf ↔ Crossed S p := by
  induction N with
  | zero =>
    intro c s out hN hI
    by_cases hq : s.queue = []
    · exact hI.done h hq
    · exfalso
      obtain ⟨e, -, -, -, -, hcx, hE, -⟩ := hI.advance h hq
      have hfin : {q | q ∈ segmentSweepEvents S ∧ c < q.1}.Finite :=
        (events_finite h).subset fun q hq => hq.1
      have hempty := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hN)
      have hmem : evPt S e ∈ {q | q ∈ segmentSweepEvents S ∧ c < q.1} :=
        ⟨hE, by rwa [← eventX_eq_evPt]⟩
      rw [hempty] at hmem
      exact hmem
  | succ N ih =>
    intro c s out hN hI
    by_cases hq : s.queue = []
    · exact hI.done h hq
    · obtain ⟨e, rest, patch, hex, hpatch, hcx, hE, hI'⟩ := hI.advance h hq
      have hlt : {q | q ∈ segmentSweepEvents S ∧ eventX S e < q.1}.ncard <
          {q | q ∈ segmentSweepEvents S ∧ c < q.1}.ncard := by
        refine Set.ncard_lt_ncard ⟨fun q hq => ⟨hq.1, hcx.trans hq.2⟩, fun hsub => ?_⟩
          ((events_finite h).subset fun q hq => hq.1)
        have := (hsub ⟨hE, by rwa [← eventX_eq_evPt]⟩).2
        rw [← eventX_eq_evPt] at this
        exact lt_irrefl _ this
      obtain ⟨events, edits, hexec, hsorted, hmem⟩ := ih _ _ _ (by omega) hI'
      refine ⟨e :: events, _, Execution.next hex hpatch hexec, ?_, ?_⟩
      · rw [filterMap_reportOf_cons, ← List.append_assoc]
        exact hsorted
      · rw [filterMap_reportOf_cons, ← List.append_assoc]
        exact hmem

private theorem Inv.of_step {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} (h : GeneralPosition S)
    {c : ℝ} {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out) {after : State ℝ n}
    {report : Option (ℝ × ℝ)} (hs : step S s = some (after, report)) :
    ∃ c' out', Inv S c' after out' := by
  by_cases hq : s.queue = []
  · simp [step, hq, extractNext] at hs
  · obtain ⟨e, rest, patch, hex, hpatch, -, -, hI'⟩ := hI.advance h hq
    rw [step_eq hex hpatch, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact ⟨_, _, hI'⟩

private theorem exists_inv_of_reachable {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : GeneralPosition S) {s : State ℝ n} (hs : Reachable S s) : ∃ c out, Inv S c s out := by
  induction hs with
  | initial =>
    obtain ⟨c₀, hc₀⟩ := exists_lt_left S
    exact ⟨c₀, [], Inv.init h hc₀⟩
  | next _ hstep ih =>
    obtain ⟨c, out, hI⟩ := ih
    exact hI.of_step h hstep

private theorem nodup_filterMap_of_inj {α β : Type*} {f : α → Option β} {l : List α}
    (hl : l.Nodup) (hf : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have ih' := ih hl fun x hx y hy =>
      hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    cases hfa : f a with
    | none =>
      rw [List.filterMap_cons_none hfa]
      exact ih'
    | some b =>
      rw [List.filterMap_cons_some hfa]
      refine List.nodup_cons.mpr ⟨fun hb => ?_, ih'⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      exact ha ((hf a (List.mem_cons_self ..) a' (List.mem_cons_of_mem _ ha') b hfa hfa') ▸ ha')

private theorem Inv.live_slots {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {c : ℝ}
    {s : State ℝ n} {out : List (ℝ × ℝ)} (hI : Inv S c s out) :
    s.status.length + s.queue.length ≤ 4 * n := by
  refine live_slots_le s hI.nodup ?_ ?_ ?_
  · have hsub : pendingEndpoints s.queue ⊆ (initial (K := ℝ) (n := n)).queue := by
      intro e he
      rw [pendingEndpoints, List.mem_filter] at he
      cases e with
      | start i => simp [initial]
      | finish i => simp [initial]
      | crossing ij z => simp [Event.crossingKey] at he
    have hlen := (hI.queue_nodup.filter _).length_le_of_subset hsub
    rw [initial_queue_length] at hlen
    exact hlen
  · refine nodup_filterMap_of_inj hI.queue_nodup fun a ha a' ha' k hk hk' => ?_
    cases a with
    | start i => simp [Event.crossingKey] at hk
    | finish i => simp [Event.crossingKey] at hk
    | crossing ij z =>
      cases a' with
      | start i => simp [Event.crossingKey] at hk'
      | finish i => simp [Event.crossingKey] at hk'
      | crossing ij' z' =>
        simp only [Event.crossingKey, Option.some.injEq] at hk hk'
        subst hk hk'
        have h1 := ((hI.crossing_mem _ z).mp ha).2.1
        have h2 := ((hI.crossing_mem _ z').mp ha').2.1
        rw [h1, Option.some.injEq] at h2
        rw [h2]
  · intro k hk
    obtain ⟨e, he, hek⟩ := List.mem_filterMap.mp hk
    cases e with
    | start i => simp [Event.crossingKey] at hek
    | finish i => simp [Event.crossingKey] at hek
    | crossing ij z =>
      simp only [Event.crossingKey, Option.some.injEq] at hek
      subst hek
      exact ((hI.crossing_mem _ z).mp he).1

private theorem pendingEndpoints_initial {n : ℕ} :
    (pendingEndpoints (initial (K := ℝ) (n := n)).queue).length = 2 * n := by
  have : pendingEndpoints (initial (K := ℝ) (n := n)).queue =
      (initial (K := ℝ) (n := n)).queue := by
    rw [pendingEndpoints, List.filter_eq_self]
    intro e he
    simp only [initial, List.mem_append, List.mem_map] at he
    rcases he with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rfl
  rw [this, initial_queue_length]

/-- **Reporting and live slots of the Bentley–Ottmann reference sweep.** For `n` closed real
line segments in general position (no vertical segment, no endpoint on another segment,
no triple intersection, and distinct endpoint or intersection points having distinct
abscissas), the sweep emits each intersection exactly once in increasing abscissa order.
The execution extracts `2 * n + m` events, where `m` is the number of reported intersections.
Every reachable state uses at most `4 * n` status and queue slots, excluding the reports
consumed by the caller. This is a property of the list-based reference sweep; no running-time
bound or space bound for a caller's output buffer is stated.

The sweep is due to Bentley and Ottmann (<https://doi.org/10.1109/TC.1979.1675432>); the
linear-space modification is due to Brown (<https://doi.org/10.1109/TC.1981.6312179>).
The event rules follow Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 4,
pp. 25–29, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>. -/
public theorem bentleyOttmann_referenceSweep {n : ℕ} (S : Fin n → (ℝ × ℝ) × (ℝ × ℝ))
    (h : GeneralPosition S) :
    (∀ s : State ℝ n, Reachable S s → s.status.length + s.queue.length ≤ 4 * n) ∧
    ∃ (events : List (Event ℝ n)) (edits : ℕ) (points : List (ℝ × ℝ)),
      Execution S initial events edits ∧
        reports S = some points ∧
        (events.filterMap fun
          | .crossing _ z => some z
          | _ => none) = points ∧
        events.length = 2 * n + points.length ∧
        points.Pairwise (fun p q => p.1 < q.1) ∧
        (∀ p, p ∈ points ↔
          ∃ i j, i ≠ j ∧ p ∈ segment ℝ (S i).1 (S i).2 ∩ segment ℝ (S j).1 (S j).2) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨c, out, hI⟩ := exists_inv_of_reachable h hs
    exact hI.live_slots
  obtain ⟨c₀, hc₀⟩ := exists_lt_left S
  obtain ⟨events, edits, hexec, hsorted, hmem⟩ := Inv.run h _ c₀ initial [] le_rfl
    (Inv.init h hc₀)
  rw [List.nil_append] at hsorted hmem
  have hlen : events.length = 2 * n + (events.filterMap reportOf).length := by
    rw [exec_length hexec, pendingEndpoints_initial]
  have hnd : (events.filterMap reportOf).Nodup :=
    hsorted.imp fun {p q} hpq hpq' => by subst hpq'; exact lt_irrefl _ hpq
  have hsub : events.filterMap reportOf ⊆ (List.finRange n ×ˢ List.finRange n).filterMap
      fun ij : Fin n × Fin n => crossingPoint S ij.1 ij.2 := by
    intro p hp
    obtain ⟨i, j, hij, hpij⟩ := (hmem p).mp hp
    exact List.mem_filterMap.mpr ⟨(i, j), List.mem_product.mpr
      ⟨List.mem_finRange i, List.mem_finRange j⟩, crossingPoint_of_mem h hij hpij⟩
  have hcount : (events.filterMap reportOf).length ≤ n * n := by
    have := (hnd.length_le_of_subset hsub).trans (List.length_filterMap_le _ _)
    rwa [List.length_product, List.length_finRange] at this
  refine ⟨events, edits, events.filterMap reportOf, hexec, ?_, ?_, hlen, hsorted, hmem⟩
  · unfold reports sweep
    rw [exec_runFuel hexec _ _ (by rw [hlen]; exact Nat.add_le_add_left hcount _)]
    simp
  · congr 1

/-- Both lists at a reachable state in general position are duplicate-free. The queue has
unique abscissas and sound crossings. A successful extraction and patch have open gaps on
either side of the event on which the respective status lists increase in height. For a
crossing the two adjacent indices and both outside links describe the entire patch. -/
public theorem reachable_geometry {n : ℕ} {S : Fin n → (ℝ × ℝ) × (ℝ × ℝ)}
    (h : GeneralPosition S) {s : State ℝ n} (hs : Reachable S s) :
    s.status.Nodup ∧ s.queue.Nodup ∧
    (∀ e ∈ s.queue, ∀ f ∈ s.queue, eventX S e = eventX S f → e = f) ∧
    CrossingQueueSound S s.queue ∧
    ∀ e rest patch, extractNext S s.queue = some (e, rest) →
      statusPatch S s.status e = some patch →
      ∃ c d, c < eventX S e ∧ eventX S e < d ∧
        (∀ t, c < t → t < eventX S e → s.status.Pairwise (fun u v => height S u t < height S v t)) ∧
        (∀ t, eventX S e < t → t < d →
          patch.status.Pairwise (fun u v => height S u t < height S v t)) ∧
        (∀ ij z, e = .crossing ij z → ∃ B u v A, ij = pairKey u v ∧
          s.status = B ++ u :: v :: A ∧
          patch = ⟨B ++ v :: u :: A, link B.getLast? (some u) ++ link (some v) A.head?,
            link B.getLast? (some v) ++ link (some u) A.head?⟩) := by
  obtain ⟨c, out, hi⟩ := exists_inv_of_reachable h hs
  refine ⟨hi.nodup, hi.queue_nodup, ?_, fun ij z hz => ((hi.crossing_mem ij z).mp hz).2.1, ?_⟩
  · intro e he f hf heq
    apply hi.evPt_inj h he hf
    apply h.distinctEventX (hi.evPt_mem he) (hi.evPt_mem hf)
    simpa only [eventX_eq_evPt] using heq
  intro e rest patch hex hp
  have hq : s.queue ≠ [] := by intro ht; simp [ht, extractNext] at hex
  obtain ⟨e', rest', patch', hx, hp', hc, _, hi'⟩ := hi.advance h hq
  rw [hex, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  rw [hp, Option.some.injEq] at hp'
  subst patch'
  obtain ⟨hperm, hmin⟩ := extractNext_spec S hex
  have hn := hi.nextEvent h (hperm.mem_iff.mp List.mem_cons_self) hmin
  have before (t : ℝ) (ht : c < t) (hte : t < eventX S e) :=
    hi.sorted t ht fun q hq => (hn.gap q hq).imp_right (fun z => hte.trans_le z)
  obtain ⟨d, hd, hgap⟩ : ∃ d, eventX S e < d ∧
      ∀ q ∈ segmentSweepEvents S, q.1 ≤ eventX S e ∨ d ≤ q.1 := by
    let F := {q | q ∈ segmentSweepEvents S ∧ eventX S e < q.1}
    by_cases hF : F.Nonempty
    · obtain ⟨p, hpe, hleast⟩ := Set.exists_min_image F Prod.fst
        ((events_finite h).subset fun _ hq => hq.1) hF
      exact ⟨p.1, hpe.2, fun q hq => or_iff_not_imp_left.mpr fun he =>
        hleast q ⟨hq, not_le.mp he⟩⟩
    obtain ⟨d, hd⟩ := exists_gt (eventX S e)
    exact ⟨d, hd, fun q hq => Or.inl (le_of_not_gt fun hlt => hF ⟨q, hq, hlt⟩)⟩
  refine ⟨c, d, hc, hd, before, fun t hxt ht => hi'.sorted t hxt fun q hq =>
    (hgap q hq).imp_right (fun z => ht.trans_le z), ?_⟩
  rintro ij z rfl
  obtain ⟨hk, hcp, -⟩ := (hi.crossing_mem ij z).mp hn.mem
  have he : pairKey ij.1 ij.2 = ij := by
    have hl := fst_le_snd_of_mem_adjacentKeys hk
    simp only [pairKey, min_eq_left hl, max_eq_right hl]
  have hne := ne_of_crossingPoint hcp
  obtain ⟨a, ⟨_, ha, hadj⟩, -⟩ := crossing_segments_adjacent_before_meeting S
    h.nonvertical h.endpoints h.noTriple h.distinctEventX hne (crossingPoint_sound S hcp)
  obtain ⟨t, hlt, htz⟩ := exists_between (max_lt (show c < z.1 from hc)
    (show a.1 < z.1 from ha.1.2))
  obtain ⟨hct, hat⟩ := max_lt_iff.mp hlt
  obtain ⟨y, y', hy, hy', _, hno⟩ := hadj t ⟨hat, htz⟩
  have hm := mem_of_pairKey_mem_adjacentKeys
    (he.symm ▸ hk : pairKey ij.1 ij.2 ∈ adjacentKeys s.status)
  have hkey : pairKey ij.1 ij.2 ∈ adjacentKeys s.status := by
    refine pairKey_mem_adjacentKeys_of_between (before t hct htz) hm.1 hm.2 hne ?_
    intro w hw
    obtain ⟨hl, hr⟩ := (hi.mem_status w).mp hw
    have htr : t ≤ (right S w).1 := htz.le.trans (hmin _ ((hi.finish_mem w).mpr hr))
    rw [← ((mem_seg h ij.1 _).mp hy).2.2, ← ((mem_seg h ij.2 _).mp hy').2.2]
    exact hno w _ ((mem_seg h w _).mpr ⟨hl.trans hct.le, htr, rfl⟩)
  rw [he] at hkey
  obtain ⟨B, u, v, A, hst, rfl⟩ := mem_adjacentKeys.mp hkey
  refine ⟨B, u, v, A, rfl, hst, ?_⟩
  rw [hst, statusPatch_crossing S z (hst ▸ hi.nodup)] at hp
  exact (Option.some.inj hp).symm

end Cslib.Algorithms.Lean.Geometry.BentleyOttmann
