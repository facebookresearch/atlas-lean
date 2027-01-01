/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeManiaDefs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2

/-!
# Edges of a PIPE MANIA route

A route can revisit a tile even at the final step. It cannot reuse an edge, in either
direction. More generally, two visits at which the stream uses the same axis at a given
tile must be the same visit. This forces the stream to go straight when it uses both of
two opposite sides of a tile.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

/-- The undirected edges traversed from the source through the list `w`. -/
def usedEdges (i : PipeManiaInstance) (w : List (ℕ × ℕ)) : Finset (Sym2 (ℕ × ℕ)) :=
  (Finset.range w.length).image fun k => s(tile i w k, tile i w (k + 1))

namespace Route

variable {i : PipeManiaInstance} {w : List (ℕ × ℕ)} {j k : ℕ} {x y z : ℕ × ℕ}

local notation "t" => tile i w

/-- Each positive traversal index up to and including the target visits a free nonsource tile. -/
theorem free_of_pos (h : Route i w) (hk : 0 < k) (hn : k ≤ target i) :
    IsFree i (t k) ∧ t k ≠ source i := by
  cases k with
  | zero => omega
  | succ k =>
    have hl := h.1
    have hm : k < w.length := by omega
    rw [tile, List.getD_cons_succ, List.getD_eq_getElem _ _ hm]
    exact h.2.1 _ (List.getElem_mem hm)

private theorem axis (a : Adjacent x y) (b : Adjacent y z) (c : Straight x y z) :
    x.1 = y.1 ↔ z.1 = y.1 := by
  rcases c with ⟨h, g⟩ | ⟨h, g⟩
  · exact iff_of_true h g.symm
  · obtain ⟨_, _, ha⟩ := a
    obtain ⟨_, _, hb⟩ := b
    unfold Toward at ha hb
    omega

/-- `x` is the previous or next tile at the visit with index `k`. -/
private def side (i : PipeManiaInstance) (w : List (ℕ × ℕ)) (k : ℕ) (x : ℕ × ℕ) : Prop :=
  (0 < k ∧ tile i w (k - 1) = x) ∨ (k < target i ∧ tile i w (k + 1) = x)

private theorem side_axis (h : Route i w) (hk : 0 < k)
    (hs : side i w k x) (hc : k < target i → Straight (t (k - 1)) (t k) (t (k + 1))) :
    (t (k - 1)).1 = (t k).1 ↔ x.1 = (t k).1 := by
  rcases hs with ⟨_, rfl⟩ | ⟨hlt, rfl⟩
  · rfl
  · have a := h.2.2.2.1 (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at a
    exact axis a (h.2.2.2.1 k hlt) (hc hlt)

private theorem visits (h : Route i w) (hj : j < k) (hk : k ≤ target i)
    (he : t j = t k) (hx : side i w j x) (hy : side i w k y) :
    x.1 = (t j).1 ↔ y.1 ≠ (t k).1 := by
  have hpos : 0 < j := by
    by_contra! hj0
    have hz : j = 0 := by omega
    rw [hz] at he
    exact (h.free_of_pos (by omega) hk).2 he.symm
  obtain ⟨ha, hb, hc⟩ := h.2.2.2.2.2.2 k hk j hj hpos he
  rw [← h.side_axis hpos hx (fun _ => ha), Ne, ← h.side_axis (hpos.trans hj) hy hc]
  exact hb

private theorem step_ne (h : Route i w) (hj : j < k) (hk : k < target i) :
    s(t j, t (j + 1)) ≠ s(t k, t (k + 1)) := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have a := h.visits (Nat.succ_lt_succ hj) hk h₂
      (x := t j) (y := t k) (Or.inl ⟨by omega, rfl⟩) (Or.inl ⟨by omega, rfl⟩)
    rw [h₁, h₂] at a
    exact iff_not_self a
  · by_cases hm : j + 1 = k
    · subst k
      exact h.2.2.2.2.1 j (by omega) h₁
    have a := h.visits (show j + 1 < k by omega) hk.le h₂
      (x := t j) (y := t (k + 1)) (Or.inl ⟨by omega, rfl⟩) (Or.inr ⟨hk, rfl⟩)
    rw [h₁, h₂] at a
    exact iff_not_self a

/-- The route uses one distinct undirected edge per traversal, even when it ends at a cross
that it has already visited. -/
theorem card_usedEdges (h : Route i w) : (usedEdges i w).card = target i := by
  rw [usedEdges, Finset.card_image_of_injOn, Finset.card_range, h.1]
  intro j hj k hk e
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  rw [h.1] at hj' hk'
  exact le_antisymm (le_of_not_gt fun a => h.step_ne a hj' e.symm)
    (le_of_not_gt fun a => h.step_ne a hk' e)

private theorem side_of_mem (h : Route i w) (he : s(x, y) ∈ usedEdges i w) :
    ∃ k ≤ target i, t k = y ∧ side i w k x := by
  obtain ⟨j, hj, e⟩ := Finset.mem_image.mp he
  rw [Finset.mem_range, h.1] at hj
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨j + 1, hj, rfl, Or.inl ⟨by omega, rfl⟩⟩
  · exact ⟨j, hj.le, rfl, Or.inr ⟨hj, rfl⟩⟩

/-- The endpoints of any edge used by the route are adjacent. -/
theorem adjacent_of_mem (h : Route i w) (he : s(x, y) ∈ usedEdges i w) : Adjacent x y := by
  obtain ⟨j, hj, e⟩ := Finset.mem_image.mp he
  rw [Finset.mem_range, h.1] at hj
  obtain ⟨d, hd, ht⟩ := h.2.2.2.1 j hj
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨d, hd, ht⟩
  · rcases ht with h | h | h | h
    · exact ⟨2, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, h.2.1.symm, h.2.2.symm⟩))⟩
    · exact ⟨3, by decide, Or.inr (Or.inr (Or.inr ⟨rfl, h.2.1.symm, h.2.2.symm⟩))⟩
    · exact ⟨0, by decide, Or.inl ⟨rfl, h.2.1.symm, h.2.2.symm⟩⟩
    · exact ⟨1, by decide, Or.inr (Or.inl ⟨rfl, h.2.1.symm, h.2.2.symm⟩)⟩

/-- Using two opposite sides forces a single straight passage between them. The two sides
cannot belong to different visits, since the passes through a cross are perpendicular. -/
theorem pass_of_opposite (h : Route i w) (hx : s(x, y) ∈ usedEdges i w)
    (hz : s(y, z) ∈ usedEdges i w) (hne : x ≠ z) (hs : Straight x y z) :
    ∃ k, 0 < k ∧ k < target i ∧ t k = y ∧ s(t (k - 1), t (k + 1)) = s(x, z) := by
  have ha := axis (h.adjacent_of_mem hx) (h.adjacent_of_mem hz) hs
  obtain ⟨j, hj, rfl, ax⟩ := h.side_of_mem hx
  obtain ⟨k, hk, he, az⟩ := h.side_of_mem (Sym2.eq_swap ▸ hz : s(z, t j) ∈ usedEdges i w)
  have hjk : j = k := by
    rcases lt_trichotomy j k with lt | eq | gt
    · have b := h.visits lt hk he.symm ax az
      rw [he] at b
      exact False.elim (iff_not_self (ha.symm.trans b))
    · exact eq
    · have b := h.visits gt hj he az ax
      rw [he] at b
      exact False.elim (iff_not_self (ha.trans b))
  subst k
  rcases ax with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases az with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact (hne rfl).elim
  · exact ⟨j, a, b, rfl, rfl⟩
  · exact ⟨j, b, a, rfl, Sym2.eq_swap⟩
  · exact (hne rfl).elim

/-- The step at an index strictly below the target is used. -/
theorem step_mem (h : Route i w) (hk : k < target i) : s(t k, t (k + 1)) ∈ usedEdges i w := by
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (h.1.symm ▸ hk), rfl⟩

/-- An endpoint of a used edge occurs somewhere in the route, possibly as the source. -/
theorem visits_of_mem (h : Route i w) (he : s(x, y) ∈ usedEdges i w) :
    ∃ k ≤ target i, t k = y := by
  obtain ⟨k, hk, e, _⟩ := h.side_of_mem he
  exact ⟨k, hk, e⟩

/-- On a well-formed instance all endpoints of used edges are free. -/
theorem free_of_mem (h : Route i w) (hw : WellFormed i) (he : s(x, y) ∈ usedEdges i w) :
    IsFree i y := by
  obtain ⟨k, hk, rfl⟩ := h.visits_of_mem he
  cases k with
  | zero => exact hw.2.2.2.1
  | succ k => exact (h.free_of_pos (by omega) hk).1

private theorem other_at (h : Route i w) (hk : 0 < k) (hn : k < target i)
    (hx : side i w k x) : ∃ z, z ≠ x ∧ side i w k z := by
  have e := h.2.2.2.2.1 (k - 1) (by omega)
  rw [show k - 1 + 2 = k + 1 by omega] at e
  rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨_, e.symm, Or.inr ⟨hn, rfl⟩⟩
  · exact ⟨_, e, Or.inl ⟨hk, rfl⟩⟩

private theorem side_mem (h : Route i w) (hk : k ≤ target i) (hx : side i w k x) :
    s(t k, x) ∈ usedEdges i w := by
  rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have e := h.step_mem (show k - 1 < target i by omega)
    rw [Nat.sub_add_cancel a, Sym2.eq_swap] at e
    exact e
  · exact h.step_mem a

/-- Away from the endpoints, a used edge has a continuation different from itself. -/
theorem other_edge (h : Route i w) (he : s(y, x) ∈ usedEdges i w)
    (hs : y ≠ source i) (ht : y ≠ t (target i)) : ∃ z, z ≠ x ∧ s(y, z) ∈ usedEdges i w := by
  obtain ⟨k, hk, rfl, ha⟩ := h.side_of_mem (Sym2.eq_swap ▸ he : s(x, y) ∈ usedEdges i w)
  have h₁ : 0 < k := Nat.pos_of_ne_zero fun e => hs (by rw [e]; rfl)
  have h₂ : k < target i := lt_of_le_of_ne hk fun e => ht (by rw [e])
  obtain ⟨z, hne, hz⟩ := h.other_at h₁ h₂ ha
  exact ⟨z, hne, h.side_mem hk hz⟩

private theorem unique_side (h : Route i w) (hj : j ≤ target i) (hk : k ≤ target i)
    (e : t j = t k) (ha : side i w j x) (hb : side i w k x) : j = k := by
  rcases lt_trichotomy j k with a | a | a
  · have hv := h.visits a hk e ha hb
    rw [e] at hv
    exact (iff_not_self hv).elim
  · exact a
  · have hv := h.visits a hj e.symm hb ha
    rw [e] at hv
    exact (iff_not_self hv).elim

/-- At an internal tile with at most three possible neighbors, using one side forces a choice
of exactly one of the two others. -/
theorem fork (h : Route i w) {u : ℕ × ℕ} (hs : y ≠ source i) (ht : y ≠ t (target i))
    (hx : s(y, x) ∈ usedEdges i w) (hxz : x ≠ z) (hxu : x ≠ u) (hzu : z ≠ u)
    (bound : ∀ v, s(y, v) ∈ usedEdges i w → v = x ∨ v = z ∨ v = u) :
    s(y, z) ∈ usedEdges i w ↔ s(y, u) ∉ usedEdges i w := by
  constructor
  · intro hz hu
    obtain ⟨j, hj, ej, ax⟩ := h.side_of_mem (Sym2.eq_swap ▸ hx : s(x, y) ∈ usedEdges i w)
    obtain ⟨k, hk, ek, az⟩ := h.side_of_mem (Sym2.eq_swap ▸ hz : s(z, y) ∈ usedEdges i w)
    obtain ⟨l, hl, el, au⟩ := h.side_of_mem (Sym2.eq_swap ▸ hu : s(u, y) ∈ usedEdges i w)
    have pair (m : ℕ) (hm : m ≤ target i) (em : t m = y) {a : ℕ × ℕ} (ha : side i w m a) :
        (m = j ∧ m = k) ∨ (m = j ∧ m = l) ∨ (m = k ∧ m = l) := by
      have dup {b : ℕ × ℕ} (hb : side i w m b) :
          (b = x ∧ m = j) ∨ (b = z ∧ m = k) ∨ (b = u ∧ m = l) := by
        have he := h.side_mem hm hb
        rw [em] at he
        rcases bound _ he with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, h.unique_side hm hj (em.trans ej.symm) hb ax⟩
        · exact Or.inr (Or.inl ⟨rfl, h.unique_side hm hk (em.trans ek.symm) hb az⟩)
        · exact Or.inr (Or.inr ⟨rfl, h.unique_side hm hl (em.trans el.symm) hb au⟩)
      have h₁ : 0 < m := Nat.pos_of_ne_zero fun e => hs (by rw [← em, e]; rfl)
      have h₂ : m < target i := lt_of_le_of_ne hm fun e => ht (by rw [← em, e])
      obtain ⟨b, hne, hb⟩ := h.other_at h₁ h₂ ha
      have := dup ha
      have := dup hb
      grind
    have a := pair j hj ej ax
    have b := pair k hk ek az
    have d := pair l hl el au
    have hsame : j = k ∧ k = l := by grind
    obtain ⟨rfl, rfl⟩ := hsame
    unfold side at ax az au
    grind
  · intro hu
    obtain ⟨v, hne, hv⟩ := h.other_edge hx hs ht
    rcases bound _ hv with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hv
    · exact (hu hv).elim

/-- If both sides of one axis are used, every interior passage through that tile is straight,
including one on the other axis. -/
theorem straight_of_opposite (h : Route i w) (hj : 0 < j) (hn : j < target i)
    (he : t j = y) (hx : s(x, y) ∈ usedEdges i w) (hz : s(y, z) ∈ usedEdges i w)
    (hne : x ≠ z) (hs : Straight x y z) : Straight (t (j - 1)) (t j) (t (j + 1)) := by
  obtain ⟨k, hk, hkt, ek, e⟩ := h.pass_of_opposite hx hz hne hs
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact (h.2.2.2.2.2.2 k hkt.le j hlt hj (he.trans ek.symm)).1
  · rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [he]
    · rw [he]
      unfold Straight at *
      omega
  · exact (h.2.2.2.2.2.2 j hn.le k hgt hk (ek.trans he.symm)).2.2 hn

end Route

end MetaMathlibExt.Complexity.NPComplete.PipeMania
