/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.Board
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.Gate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An independent set in the tiled graph

The only connections between cells are the vertical and horizontal implications and the
exclusions on the top row. The two guards implement the left and right boundary conditions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness

/-- The vertices of the tiled graph, including both guards in every cell. -/
abbrev Node (m n : ℕ) := Site m n × Fin 262

/-- The tiled graph on an `m` by `2n` mask. -/
def tiled (m n : ℕ) (bits : List Bool) : SimpleGraph (Node m n) :=
  SimpleGraph.fromRel fun ⟨p, u⟩ ⟨q, v⟩ =>
    (p = q ∧ ((cell (enabled bits p)).Adj u v ∨
      (p.2.val = 0 ∧ u = 260 ∧ v = 35) ∨ (p.2.val + 1 = 2 * n ∧ u = 261 ∧ v = 44))) ∨
    (p.1.val + 1 = q.1.val ∧ p.2 = q.2 ∧ u = 36 ∧ v = 17) ∨
    (p.1 = q.1 ∧ p.2.val + 1 = q.2.val ∧ ((u = 44 ∧ v = 35) ∨
      (p.1.val = 0 ∧ p.2.val % 2 = 0 ∧ u = 17 ∧ v = 17)))

/-- The independent set threshold for the whole mask. -/
abbrev quota (m n : ℕ) := m * (2 * n) * 126

open DominatingSetPartialGrid.Gadgets (nbhdOf listAdj mem_nbhdOf_iff)

private def exposed (i : ℕ) : Bool := [17, 35, 36, 44, 260, 261].contains i

-- Check the two incidence lists using `nbhdOf`, reserving one slot per contact.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in -- Scan 320 edges for every vertex in both cells.
private theorem incidence (f : Bool) : ((List.range 262).all fun i =>
    decide ((nbhdOf (cellEdges f) i).length ≤ if exposed i then 2 else 3)) = true := by
  cases f <;> decide +kernel

private def Internal {m n : ℕ} (bits : List Bool) (v w : Node m n) :=
  v.1 = w.1 ∧ (cell (enabled bits v.1)).Adj v.2 w.2

private theorem external_unique {m n : ℕ} {bits : List Bool} {v w u : Node m n}
    (hw : (tiled m n bits).Adj v w) (hu : (tiled m n bits).Adj v u)
    (hw' : ¬ Internal bits v w) (hu' : ¬ Internal bits v u) : w = u := by
  obtain ⟨p, i⟩ := v
  obtain ⟨q, j⟩ := w
  obtain ⟨r, k⟩ := u
  have h (a : Site m n) (b : Fin 262) (he : (tiled m n bits).Adj (p, i) (a, b))
      (hi : ¬ Internal bits (p, i) (a, b)) :
      (p = a ∧ p.2.val = 0 ∧ ((i = 260 ∧ b = 35) ∨ (i = 35 ∧ b = 260))) ∨
      (p = a ∧ p.2.val + 1 = 2 * n ∧ ((i = 261 ∧ b = 44) ∨ (i = 44 ∧ b = 261))) ∨
      (p.1.val + 1 = a.1.val ∧ p.2 = a.2 ∧ i = 36 ∧ b = 17) ∨
      (a.1.val + 1 = p.1.val ∧ a.2 = p.2 ∧ i = 17 ∧ b = 36) ∨
      (p.1 = a.1 ∧ p.2.val + 1 = a.2.val ∧ i = 44 ∧ b = 35) ∨
      (a.1 = p.1 ∧ a.2.val + 1 = p.2.val ∧ i = 35 ∧ b = 44) ∨
      (p.1.val = 0 ∧ p.1 = a.1 ∧ i = 17 ∧ b = 17 ∧ ((p.2.val % 2 = 0 ∧
        p.2.val + 1 = a.2.val) ∨ (a.2.val % 2 = 0 ∧ a.2.val + 1 = p.2.val))) := by
    simp only [tiled, SimpleGraph.fromRel_adj, Internal] at he hi
    rcases he.2 with (⟨ha, h | ⟨h, h'⟩ | ⟨h, h'⟩⟩ | hd | ⟨hx, hy, hb | ⟨h0, ho, hb⟩⟩) |
        ⟨ha, h | ⟨h, h'⟩ | ⟨h, h'⟩⟩ | hd | ⟨hx, hy, hb | ⟨h0, ho, hb⟩⟩
    · exact (hi ⟨ha, h⟩).elim
    · exact .inl ⟨ha, h, .inl h'⟩
    · exact .inr (.inl ⟨ha, h, .inl h'⟩)
    · exact .inr (.inr (.inl hd))
    · exact .inr (.inr (.inr (.inr (.inl ⟨hx, hy, hb⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h0, hx, hb.1, hb.2, .inl ⟨ho, hy⟩⟩)))))
    · subst a; exact (hi ⟨rfl, h.symm⟩).elim
    · subst a; exact .inl ⟨rfl, h, .inr h'.symm⟩
    · subst a; exact .inr (.inl ⟨rfl, h, .inr h'.symm⟩)
    · exact .inr (.inr (.inr (.inl ⟨hd.1, hd.2.1, hd.2.2.symm⟩)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hx, hy, hb.symm⟩)))))
    · rw [hx] at h0
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h0, hx.symm, hb.2, hb.1, .inr ⟨ho, hy⟩⟩)))))
  have h1 := h q j hw hw'
  have h2 := h r k hu hu'
  simp only [Prod.ext_iff, Fin.ext_iff] at h1 h2 ⊢
  omega

private theorem external_contact {m n : ℕ} {bits : List Bool} {v w : Node m n}
    (hw : (tiled m n bits).Adj v w) (hw' : ¬ Internal bits v w) : exposed v.2.val := by
  obtain ⟨p, i⟩ := v
  obtain ⟨q, j⟩ := w
  simp only [tiled, SimpleGraph.fromRel_adj, Internal] at hw hw'
  have hs : ∀ f, (cell f).Adj j i → (cell f).Adj i j := fun _ h => h.symm
  have h : i = 17 ∨ i = 35 ∨ i = 36 ∨ i = 44 ∨ i = 260 ∨ i = 261 := by grind
  change exposed i.val = true
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

open Classical in
/-- For every mask, at most three edges of the tiled graph meet any one vertex. -/
theorem subcubic (m n : ℕ) (bits : List Bool) (v : Node m n) :
    (tiled m n bits).degree v ≤ 3 := by
  classical
  let s := (tiled m n bits).neighborFinset v
  let a := s.filter (Internal bits v)
  let b := s.filter (fun w => ¬Internal bits v w)
  have hsub : s ⊆ a ∪ b := by
    intro w hw
    by_cases h : Internal bits v w
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩)
  let f := enabled bits v.1
  let es := cellEdges f
  have ha : a.card ≤ (nbhdOf es v.2.val).length := by
    apply le_trans _ (List.toFinset_card_le _)
    apply Finset.card_le_card_of_injOn (fun w => w.2.val)
    · intro w hw
      have he := (Finset.mem_filter.mp hw).2.2
      rw [cell, SimpleGraph.fromRel_adj] at he
      apply List.mem_toFinset.mpr
      rw [mem_nbhdOf_iff, listAdj, List.any_eq_true]
      rcases he.2 with he | he
      · exact ⟨_, he, decide_eq_true (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨_, he, decide_eq_true (.inr ⟨rfl, rfl⟩)⟩
    · intro i hi j hj h
      exact Prod.ext ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.1)
        (Fin.ext h)
  have hb : b.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w hw u hu
    obtain ⟨hw, hw'⟩ := Finset.mem_filter.mp hw
    obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
    exact external_unique ((SimpleGraph.mem_neighborFinset (tiled m n bits) v _).mp hw)
      ((SimpleGraph.mem_neighborFinset (tiled m n bits) v _).mp hu) hw' hu'
  have hbound := ha.trans (of_decide_eq_true (List.all_eq_true.mp (incidence f) _
    (List.mem_range.mpr v.2.isLt)))
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  split at hbound
  · omega
  · rename_i hn
    have he : b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw, hw'⟩ := Finset.mem_filter.mp hw
      exact hn (external_contact ((SimpleGraph.mem_neighborFinset (tiled m n bits) v _).mp hw) hw')
    simpa [he]

variable {m n : ℕ}

private def slice (s : Finset (Node m n)) (p : Site m n) :=
  Finset.univ.filter fun i : Fin 262 => (p, i) ∈ s

private theorem mem_slice {s : Finset (Node m n)} {p : Site m n} {i : Fin 262} :
    i ∈ slice s p ↔ (p, i) ∈ s := by simp [slice]

-- Apply `Finset.card_eq_sum_card_fiberwise` to the projection onto the site.
private theorem card_slices (s : Finset (Node m n)) : s.card = ∑ p, (slice s p).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun p _ => Finset.card_bij (fun v _ => v.2) ?_ ?_ ?_
  · rintro ⟨q, j⟩ h
    obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp h
    exact mem_slice.mpr hm
  · intro a ha b hb h
    exact Prod.ext (((Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2.symm) h
  · intro i hi
    exact ⟨(p, i), Finset.mem_filter.mpr ⟨mem_slice.mp hi, rfl⟩, rfl⟩

private theorem quota_eq (m n : ℕ) : quota m n = ∑ _ : Site m n, 126 := by
  simp [Site, quota]

private theorem read_array {bits : List Bool} {s : Finset (Node m n)}
    (hs : (tiled m n bits).IsIndepSet s) (hk : quota m n ≤ s.card) : Accepts m n bits := by
  have hy (p : Site m n) : (cell (enabled bits p)).IsIndepSet (slice s p) := by
    intro i hi j hj hne h
    apply hs (mem_slice.mp hi) (mem_slice.mp hj) (by simp [hne])
    rw [tiled, SimpleGraph.fromRel_adj]
    exact ⟨by simp [hne], .inl (.inl ⟨rfl, .inl h⟩)⟩
  have hle (p : Site m n) (_ : p ∈ Finset.univ) := cell_bound _ _ (hy p)
  rw [quota_eq, card_slices] at hk
  have hit (p : Site m n) := cell_read _ _ (hy p)
    ((Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) hk) p
      (Finset.mem_univ _))
  have deny {p q : Site m n} {i j : Fin 262} (hi : i ∈ slice s p) (hj : j ∈ slice s q)
      (he : (tiled m n bits).Adj (p, i) (q, j)) := hs (mem_slice.mp hi) (mem_slice.mp hj) he.ne he
  refine ⟨fun p => decide (17 ∈ slice s p), fun p => decide (35 ∈ slice s p), ?_⟩
  simp only [decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q h1 h2 hq
    by_contra hp
    apply deny ((hit p).2.2.1.mpr hp) hq
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp, .inl (.inr (.inl ⟨h1, h2, rfl, rfl⟩))⟩
  · intro p q h1 h2 hq
    by_contra hp
    apply deny ((hit p).2.2.2.mpr hp) hq
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp, .inl (.inr (.inr ⟨h1, h2, .inl ⟨rfl, rfl⟩⟩))⟩
  · intro p q h0 h1 h2 h3 hp hq
    apply deny hp hq
    have hne : p ≠ q := by rintro rfl; omega
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp [hne], .inl (.inr (.inr ⟨h1, h3, .inr ⟨h0, h2, rfl, rfl⟩⟩))⟩
  · intro p h0 hp
    apply deny (hit p).1 hp
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp, .inl (.inl ⟨rfl, .inr (.inl ⟨h0, rfl, rfl⟩)⟩)⟩
  · intro p h0
    by_contra hp
    apply deny (hit p).2.1 ((hit p).2.2.2.mpr hp)
    exact (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp, .inl (.inl ⟨rfl, .inr (.inr ⟨h0, rfl, rfl⟩)⟩)⟩

private theorem write_array {bits : List Bool} (h : Accepts m n bits) :
    ∃ s : Finset (Node m n), (tiled m n bits).IsIndepSet s ∧ quota m n ≤ s.card := by
  classical
  obtain ⟨x, y, down, across, excl, left, right⟩ := h
  choose a ha hk hx hy using fun p => cell_write (enabled bits p) (x p) (y p)
  have hit (p : Site m n) := cell_read _ _ (ha p) (hk p)
  let s := Finset.univ.filter (fun v : Node m n => v.2 ∈ a v.1)
  refine ⟨s, ?_, ?_⟩
  · have check (r : Node m n → Node m n → Prop)
        (hr : ∀ u v, u ∈ s → v ∈ s → u ≠ v → r u v → False) :
        (SimpleGraph.fromRel r).IsIndepSet s := by
      intro u hu v hv hne h
      exact ((SimpleGraph.fromRel_adj _ _ _).mp h).2.elim (hr u v hu hv hne) (hr v u hv hu hne.symm)
    unfold tiled
    apply check
    rintro ⟨p, i⟩ ⟨q, j⟩ hi hj hne h
    replace hi : i ∈ a p := (Finset.mem_filter.mp hi).2
    replace hj : j ∈ a q := (Finset.mem_filter.mp hj).2
    rcases h with ⟨rfl, ht | ⟨h0, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩⟩ | ⟨h1, h2, rfl, rfl⟩ |
      ⟨h1, h2, h'⟩
    · exact ha p hi hj ht.ne ht
    · exact left p h0 ((hy p).mp hj)
    · have he := (hit p).2.2.2.mp hj
      rw [hx, hy] at he
      exact he (right p h0)
    · exact (hit p).2.2.1.mp hi ((hx p).mpr (down p q h1 h2 ((hx q).mp hj)))
    · rcases h' with ⟨rfl, rfl⟩ | ⟨h0, ho, rfl, rfl⟩
      · have he := (hit p).2.2.2.mp hi
        rw [hx, hy] at he
        exact he (across p q h1 h2 ((hy q).mp hj))
      · exact excl p q h0 h1 ho h2 ((hx p).mp hi) ((hx q).mp hj)
  · have hslice (p : Site m n) : slice s p = a p := by ext i; simp [slice, s]
    rw [card_slices, quota_eq]
    exact Finset.sum_le_sum fun p _ => (hslice p ▸ (hk p).ge)

/-- The entire mask accepts exactly when the tiled graph reaches its independent set quota. -/
theorem tiled_iff (m n : ℕ) (bits : List Bool) :
    (∃ s : Finset (Node m n), (tiled m n bits).IsIndepSet s ∧ quota m n ≤ s.card) ↔
      Accepts m n bits :=
  ⟨fun ⟨_, hs, hk⟩ => read_array hs hk, write_array⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
