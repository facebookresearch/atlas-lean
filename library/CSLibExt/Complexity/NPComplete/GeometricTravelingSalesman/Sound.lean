/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Transition

/-!
# Assignment determined by a tour

A circuit within the distance bound determines one Boolean value per row. In each
column at least one literal matches its row value.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

private def root (i : ℕ) : Pt := (12, 60 * i + 35)
private def tip (i : ℕ) : Pt := (18, 60 * i + 35)

private theorem root_mem (n m i : ℕ) (hi : i < 2 * n + 2) : root i ∈ frame n m := by
  by_cases h : i = 0 ∨ i = 2 * n + 1
  · apply List.mem_append_left; apply List.mem_append_left
    rcases h with rfl | rfl <;> simp [closure, root]; omega
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(i - 1) / 2, List.mem_range.mpr (by omega), mem_bridge.mpr (Or.inr (Or.inr ?_))⟩
  refine ⟨if i % 2 = 1 then 0 else 10, by split <;> decide, ?_⟩
  unfold root; split <;> ext <;> dsimp <;> omega

private theorem left_shape {n m : ℕ} {x : Pt} (hx : x ∈ frame n m) (hb : x.1 ≤ 18) :
    (x.1 = 0 ∨ ((x.1 = 6 ∨ x.1 = 12) ∧ (x.2 = 35 ∨ x.2 = 120 * n + 95)) ∨
      (x.1 = 18 ∧ x.2 % 60 = 35) ∨ (x.1 = 12 ∧ ∃ k < n,
        120 * k + 95 ≤ x.2 ∧ x.2 ≤ 120 * k + 155)) := by
  simp only [frame, List.mem_append, List.mem_flatMap, List.mem_range, lhs, rhs, mem_bridge] at hx
  rcases hx with (hx | ⟨k, _, h⟩) | ⟨k, hk, h⟩
  · simp only [closure, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hx
    rcases hx with ((rfl | rfl | rfl) | ⟨v, _, rfl⟩) | (rfl | rfl | rfl) <;> dsimp <;> omega
  · rcases h with rfl | rfl | ⟨v, _, rfl⟩ <;> dsimp at hb <;> omega
  · rcases h with rfl | rfl | ⟨v, hv, rfl⟩
    · right; right; left; dsimp; omega
    · right; right; left; dsimp; omega
    · right; right; right; exact ⟨rfl, k, hk, by dsimp; omega⟩

private def nextRoot (n i : ℕ) : Pt :=
  if i = 0 ∨ i = 2 * n + 1 then (6, 60 * i + 35)
  else (12, if i % 2 = 1 then 60 * i + 41 else 60 * i + 29)

private theorem same_y {p q : Pt} (h : sq p q ≤ 36)
    (d : p.1 - q.1 + (q.1 - p.1) = 6) : p.2 = q.2 := by
  unfold sq at h
  rw [d] at h
  have hz : (p.2 - q.2 + (q.2 - p.2)) ^ 2 = 0 := by omega
  have := eq_zero_of_pow_eq_zero hz
  omega

private theorem root_near {n m i : ℕ} {x : Pt} (hi : i < 2 * n + 2)
    (hx : x ∈ frame n m) (hne : root i ≠ x) (hd : sq (root i) x ≤ 36) :
    x = tip i ∨ x = nextRoot n i := by
  have hb := sq_bound (n := 6) hd
  have hy := (frame_box hx).2.1
  have hv := same_y hd
  unfold root at hb hv hne
  dsimp only at hb hv
  have hne' : x.1 ≠ 12 ∨ x.2 ≠ 60 * i + 35 := by
    by_contra! h; exact hne (Prod.ext h.1.symm h.2.symm)
  have hs := left_shape hx (by omega)
  unfold tip nextRoot
  rcases hs with h | ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, k, hk, hu, hl⟩
  · omega
  · right; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
  · left; exact Prod.ext ha (by dsimp; omega)
  · right; split_ifs <;> apply Prod.ext <;> dsimp <;> omega

namespace Circuit

variable {n m : ℕ} {g : Grid} (C : Circuit n m g)

private theorem from_frame (hm : 0 < m) {p q : Pt} (hp : p ∈ frame n m) (h : C.Adj p q) :
    (q ∈ frame n m ∧ sq p q ≤ 36) ∨
    (∃ i < 2 * n + 2, p = tip i ∧ (q = cell g i 0 12 ∨ q = cell g i 0 18)) ∨
    p.1 = 38 * m + 22 := by
  have hq := (C.mem h).2
  simp only [board, List.mem_append] at hq
  rcases hq with (hf | hc) | ht
  · exact Or.inl ⟨hf, C.near_body hm h (Or.inl hp) (Or.inl hf)⟩
  · have hd := C.near_body hm h (Or.inl hp) (Or.inr hc)
    obtain ⟨i, hi, j, hj, k, hk, rfl⟩ := mem_cells.mp hc
    rcases (frame_cell hp g i j k hj hk hd).2 with ⟨rfl, e, h⟩ | ⟨_, rfl, _⟩
    · right; left; exact ⟨i, hi, e, h.imp (congrArg _) (congrArg _)⟩
    · exact Or.inr (Or.inr rfl)
  · obtain ⟨i, _, j, hj, k, hk, rfl⟩ := mem_gaps.mp ht
    exact (Nat.not_lt.mpr (C.short hm h) (frame_gap hp i j k hj hk)).elim

private theorem forced_left (hm : 0 < m) (i : ℕ) (hi : i < 2 * n + 2) : C.Adj (root i) (tip i) := by
  have hr := root_mem n m i hi
  refine (C.force (x := tip i) (y := nextRoot n i)
    (List.mem_append_left _ (List.mem_append_left _ hr)) ?_).1
  intro z hz
  rcases C.from_frame hm hr hz with ⟨h, hd⟩ | ⟨r, _, e, _⟩ | e
  · exact root_near hi h (C.ne hz) hd
  · simp [root, tip] at e
  · simp [root] at e

private theorem init (hm : 0 < m) (i : ℕ) (hi : i < 2 * n + 2) :
    C.used i 0 12 36 = !(C.used i 0 18 36) := by
  have hr := C.forced_left hm i hi
  have ht := (C.mem hr).2
  have ht' : tip i ∈ frame n m := by
    have h := root_mem n m i hi
    simp only [board, List.mem_append, mem_cells, mem_gaps] at ht
    rcases ht with (h | ⟨r, _, s, _, v, hv, e⟩) | ⟨r, _, s, _, v, hv, e⟩
    · exact h
    · have := (cell_box g r s v hv).1; rw [e] at this; simp [tip] at this
    · have := (gap_box r s v hv).1; rw [e] at this; simp [tip] at this
  have hx := exits_left g i 0
  have he : C.Adj (tip i) (cell g i 0 12) ↔ ¬ C.Adj (tip i) (cell g i 0 18) := by
    apply C.alt (C.symm hr)
    · simp [root, hx.1]
    · simp [root, hx.2]
    · simp [hx.1, hx.2]
    intro z hz
    rcases C.from_frame hm ht' hz with ⟨h, hd⟩ | ⟨r, _, e, he⟩ | e
    · left
      have hb := sq_bound (n := 6) hd
      have hne := C.ne hz
      have hv := same_y hd
      obtain ⟨ha, _, hu⟩ := frame_box h
      unfold root tip at *
      dsimp only at hb hv
      have hne' : z.1 ≠ 18 ∨ z.2 ≠ 60 * i + 35 := by
        by_contra! hh; exact hne (Prod.ext hh.1.symm hh.2.symm)
      apply Prod.ext <;> dsimp <;> omega
    · have hir : i = r := by simp [tip] at e; omega
      subst r; exact Or.inr he
    · simp [tip] at e
  have he' : C.Adj (cell g i 0 12) (tip i) ↔ ¬ C.Adj (cell g i 0 18) (tip i) := by
    exact (show C.Adj _ _ ↔ C.Adj (tip i) (cell g i 0 12) from ⟨C.symm, C.symm⟩).trans
      (he.trans (not_congr ⟨C.symm, C.symm⟩))
  change decide (C.Adj (cell g i 0 12) (tip i)) = !decide (C.Adj (cell g i 0 18) (tip i))
  simp [he']

def assignment (i : ℕ) := C.used i 0 18 36

private theorem state {i j : ℕ} (hi : i < 2 * n + 2) (hj : j < m) :
    C.used i j 12 36 = (!C.assignment i) ∧ C.used i j 18 36 = C.assignment i := by
  induction j with
  | zero => exact ⟨C.init hj i hi, rfl⟩
  | succ j ih =>
    obtain ⟨hl, hr⟩ := ih (by omega)
    obtain ⟨ha, hb, _⟩ := C.transition hi (by omega) (C.assignment i) hl hr
    rw [← ha, ← hb]
    have h₁ := left_pts g i j m
    have h₂ := right_pts g i j m hj
    constructor <;> rw [Bool.eq_iff_iff] <;>
      simp only [used, decide_eq_true_eq, h₁.1, h₁.2, h₂.1, h₂.2] <;> exact ⟨C.symm, C.symm⟩

include C in
theorem sat : Sat n m g := by
  refine ⟨C.assignment, fun j hj => ?_⟩
  by_contra! h
  have H (i : ℕ) (hi : i < 2 * n + 3) :
      i < 2 * n + 2 ∧ C.Adj (cell g i j 1) (gap i j 4) := by
    induction i with
    | zero => simpa using C.allocated hi hj
    | succ i ih =>
      rcases C.allocated hi hj with ha | ⟨r, he, hr⟩
      · exact ha
      have hir := Nat.succ.inj he
      subst r
      obtain ⟨hi', hu⟩ := ih (by omega)
      obtain ⟨hl,hl'⟩ := C.state hi' hj
      have ht := (C.transition hi' hj (C.assignment i) hl hl').2.2 hu hr
      have hbad := h i hi'
      simp [ht] at hbad
  exact (Nat.lt_irrefl _ (H (2 * n + 2) (by omega)).1)

end Circuit
end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
