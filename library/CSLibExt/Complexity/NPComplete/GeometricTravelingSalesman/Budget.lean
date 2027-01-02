/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Circuit
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tightness of the tour bound

In an instance with at least one column, a feasible circuit has exactly two arcs
crossing each token boundary. Other arcs have length six and every arc has length at
most seven.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

def boxes (n m : ℕ) : Finset (ℕ × ℕ) := Finset.range (2 * n + 3) ×ˢ Finset.range m

def block (t : ℕ × ℕ) := token.map (shift t.1 t.2)

theorem mem_block {t : ℕ × ℕ} {p : Pt} : p ∈ block t ↔ ∃ k < 6, gap t.1 t.2 k = p := by
  rw [block, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    exact ⟨k, hk, by rw [gap, List.getD_eq_getElem _ _ hk]⟩
  · rintro ⟨k, hk, rfl⟩
    have h : k < token.length := hk
    exact ⟨token[k], List.getElem_mem _, by rw [gap, List.getD_eq_getElem _ _ h]⟩

theorem box_mem {n m : ℕ} {t : ℕ × ℕ} : t ∈ boxes n m ↔ t.1 < 2 * n + 3 ∧ t.2 < m := by
  simp [boxes]

theorem in_board {n m : ℕ} (g : Grid) {t : ℕ × ℕ} (ht : t ∈ boxes n m) {p : Pt}
    (hp : p ∈ block t) : p ∈ board n m g := by
  exact List.mem_append_right _ (mem_gaps.mpr
    ⟨_, (box_mem.mp ht).1, _, (box_mem.mp ht).2, mem_block.mp hp⟩)

theorem block_sep {s t : ℕ × ℕ} {p q : Pt} (hp : p ∈ block s) (hq : q ∈ block t)
    (h : sq p q ≤ 64) : s = t := by
  obtain ⟨k, hk, rfl⟩ := mem_block.mp hp
  obtain ⟨v, hv, rfl⟩ := mem_block.mp hq
  have a := gap_box s.1 s.2 k hk
  have b := gap_box t.1 t.2 v hv
  have := sq_bound (n := 8) h
  exact Prod.ext (by omega) (by omega)

theorem nongap {n m : ℕ} {g : Grid} {p : Pt} (h : p ∈ frame n m ∨ p ∈ cells n m g)
    {t : ℕ × ℕ} (ht : t ∈ boxes n m) : p ∉ block t := by
  intro hp
  obtain ⟨k, hk, rfl⟩ := mem_block.mp hp
  rcases h with h | h
  · have := frame_gap h t.1 t.2 k (box_mem.mp ht).2 hk
    rw [sq_self] at this; omega
  · obtain ⟨i, _, j, _, v, hv, he⟩ := mem_cells.mp h
    have := (gap_cell g t.1 t.2 k i j v hk hv (by rw [he, sq_self]; decide)).2.1
    rw [he, sq_self] at this; omega

theorem block_far {n m : ℕ} {g : Grid} {t : ℕ × ℕ} {p q : Pt}
    (ht : t ∈ boxes n m) (hp : p ∈ block t) (hq : q ∈ board n m g) (hne : q ∉ block t) :
    36 < sq p q := by
  by_contra! h
  obtain ⟨k, hk, rfl⟩ := mem_block.mp hp
  simp only [board, List.mem_append, mem_cells, mem_gaps] at hq
  rcases hq with (hf | ⟨i, _, j, _, v, hv, rfl⟩) | ⟨i, _, j, _, v, hv, rfl⟩
  · rw [sq_flip] at h
    have := frame_gap hf t.1 t.2 k (box_mem.mp ht).2 hk; omega
  · have := (gap_cell g t.1 t.2 k i j v hk hv (by omega)).2.1; omega
  · obtain ⟨h₁,h₂⟩ := gap_separated t.1 t.2 k i j v hk hv (by omega)
    exact hne (mem_block.mpr ⟨v, hv, by rw [h₁, h₂]⟩)

def Cross (t : ℕ × ℕ) (e : Arc) : Prop :=
  (e.1 ∈ block t ∧ e.2 ∉ block t) ∨ (e.2 ∈ block t ∧ e.1 ∉ block t)

instance instDecidableCross (t : ℕ × ℕ) (e : Arc) : Decidable (Cross t e) := by
  unfold Cross; infer_instance

def charge (n m : ℕ) (e : Arc) := ((boxes n m).filter fun t => Cross t e).card

private theorem owner_le (n m : ℕ) (p : Pt) :
    ((boxes n m).filter fun t => p ∈ block t).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro s hs t ht
  exact block_sep (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
    (by rw [sq_self]; decide)

private theorem charge_le (n m : ℕ) (e : Arc) : charge n m e ≤ 2 := by
  let owners (p : Pt) := (boxes n m).filter fun t => p ∈ block t
  have hs : ((boxes n m).filter fun t => Cross t e) ⊆ owners e.1 ∪ owners e.2 := by
    intro t ht
    obtain ⟨h, hh⟩ := Finset.mem_filter.mp ht
    simp only [owners, Finset.mem_union, Finset.mem_filter, h, true_and]
    exact hh.imp And.left And.left
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (owner_le n m _) (owner_le n m _)))

private theorem charge_one {n m : ℕ} {e : Arc} (h : sq e.1 e.2 ≤ 64) : charge n m e ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro t ht s hs
  have h₁ := (Finset.mem_filter.mp ht).2
  have h₂ := (Finset.mem_filter.mp hs).2
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    apply block_sep h₁.1 h₂.1
  · rw [sq_self]; decide
  · exact h
  · rwa [sq_flip]
  · rw [sq_self]; decide

namespace Circuit

variable {n m : ℕ} {g : Grid} (C : Circuit n m g)

def across (t : ℕ × ℕ) := C.edges.filter (Cross t)

theorem two_le {t : ℕ × ℕ} (ht : t ∈ boxes n m) : 2 ≤ (C.across t).card := by
  have hp : gap t.1 t.2 0 ∈ block t := mem_block.mpr ⟨0, by decide, rfl⟩
  have hq : (18, 35) ∈ frame n m := by simp [frame, closure]
  have hz : (18, 35) ∈ board n m g := List.mem_append_left _ (List.mem_append_left _ hq)
  have hn := nongap (g := g) (Or.inl hq) ht
  obtain ⟨e, he, a, b⟩ := C.exits (· ∈ block t) _ (in_board g ht hp) hp _ hz hn
  obtain ⟨f, hf, c, d⟩ := C.exits (· ∉ block t) _ hz hn _ (in_board g ht hp) (not_not.mpr hp)
  exact Finset.one_lt_card.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl ⟨a,b⟩⟩, f,
    Finset.mem_filter.mpr ⟨hf, Or.inr ⟨not_not.mp d,c⟩⟩, by rintro rfl; exact c a⟩

private theorem arc_le (hm : 0 < m) (e : Arc) (he : e ∈ C.edges) : 6 + charge n m e ≤ price e := by
  obtain ⟨hp, hq⟩ := C.points e he
  have h₀ : 6 ≤ price e := by
    by_contra! h
    have := (price_le e.1 e.2 5).mp (by exact Nat.le_of_lt_succ h)
    exact Nat.not_lt.mpr this (board_min hm hp hq (C.ne (Or.inl he)))
  by_cases h : 8 ≤ price e
  · have := charge_le n m e; omega
  have hs := (price_le e.1 e.2 7).mp (Nat.le_of_lt_succ (Nat.lt_of_not_ge h))
  have h₁ := charge_one (n := n) (m := m) (e := e) (by exact hs.trans (by decide))
  by_cases hz : charge n m e = 0
  · omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨ht,hc⟩ := Finset.mem_filter.mp ht
  have hh : 36 < sq e.1 e.2 := by
    rcases hc with ⟨x,y⟩ | ⟨x,y⟩
    · exact block_far ht x hq y
    · rw [sq_flip]; exact block_far ht x hp y
  have ht' : ¬ price e ≤ 6 := fun ha => Nat.not_lt.mpr ((price_le _ _ _).mp ha) hh
  omega

theorem tight (hm : 0 < m) : (∀ e ∈ C.edges, 6 + charge n m e = price e) ∧
    ∀ t ∈ boxes n m, 2 = (C.across t).card := by
  have hsum : (∑ e ∈ C.edges, charge n m e) = ∑ t ∈ boxes n m, (C.across t).card := by
    have aux {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
        (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by simp [Finset.sum_boole]
    simp only [charge, across, aux]
    rw [Finset.sum_comm]
  have hcount : (∑ t ∈ boxes n m, 2) = 2 * ((2 * n + 3) * m) := by
    simp [boxes, Nat.mul_comm]
  have htotal := Finset.sum_le_sum (C.arc_le hm)
  have hmin := Finset.sum_le_sum (fun t ht => C.two_le ht)
  have he : (∑ e ∈ C.edges, (6 + charge n m e)) =
      6 * (board n m g).length + ∑ t ∈ boxes n m, (C.across t).card := by
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, C.size, smul_eq_mul, Nat.mul_comm]
  have hmax := C.bound
  constructor
  · apply (Finset.sum_eq_sum_iff_of_le (C.arc_le hm)).mp; omega
  · apply (Finset.sum_eq_sum_iff_of_le (fun t ht => C.two_le ht)).mp; omega

private theorem short_arc (hm : 0 < m) (e : Arc) (he : e ∈ C.edges) : sq e.1 e.2 ≤ 49 := by
  have h := (C.tight hm).1 e he
  have h₂ := charge_le n m e
  have h₈ := (price_le e.1 e.2 8).mp (by change price e ≤ 8; omega)
  have h₁ := charge_one (n := n) (m := m) (e := e) h₈
  exact (price_le e.1 e.2 7).mp (by change price e ≤ 7; omega)

theorem short (hm : 0 < m) {p q : Pt} (h : C.Adj p q) : sq p q ≤ 49 := by
  rcases h with h | h
  · exact C.short_arc hm _ h
  · rw [sq_flip]; exact C.short_arc hm _ h

theorem near (hm : 0 < m) {p q : Pt} (h : C.Adj p q)
    (h₀ : ∀ t ∈ boxes n m, p ∈ block t ↔ q ∈ block t) : sq p q ≤ 36 := by
  have aux (a b : Pt) (he : (a, b) ∈ C.edges)
      (hab : ∀ t ∈ boxes n m, a ∈ block t ↔ b ∈ block t) : sq a b ≤ 36 := by
    have hz : charge n m (a, b) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      simp [Cross, hab t ht] at he
    apply (price_le _ _ 6).mp
    rw [← (C.tight hm).1 _ he, hz]
  rcases h with h | h
  · exact aux _ _ h h₀
  · rw [sq_flip]; exact aux _ _ h fun t ht => (h₀ t ht).symm

theorem near_body (hm : 0 < m) {p q : Pt} (h : C.Adj p q)
    (hp : p ∈ frame n m ∨ p ∈ cells n m g) (hq : q ∈ frame n m ∨ q ∈ cells n m g) :
    sq p q ≤ 36 := by
  apply C.near hm h
  exact fun _ ht => iff_of_false (nongap hp ht) (nongap hq ht)

end Circuit
end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
