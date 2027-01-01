/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Budget

/-!
# The vertical interfaces

Each interface is connected to at least one of the two adjacent tiles, and each
such connection uses both ports on that side.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

variable {n m : ℕ} {g : Grid}

theorem cell_mem (g : Grid) {i j k : ℕ} (hi : i < 2 * n + 2) (hj : j < m) (hk : k < 36) :
    cell g i j k ∈ cells n m g := mem_cells.mpr ⟨i, hi, j, hj, k, hk, rfl⟩

theorem gap_mem (g : Grid) {i j k : ℕ} (hi : i < 2 * n + 3) (hj : j < m) (hk : k < 6) :
    gap i j k ∈ board n m g :=
  List.mem_append_right _ (mem_gaps.mpr ⟨i, hi, j, hj, k, hk, rfl⟩)

namespace Circuit

variable (C : Circuit n m g)

theorem force {p x y : Pt} (hp : p ∈ board n m g)
    (h : ∀ z, C.Adj p z → z = x ∨ z = y) : C.Adj p x ∧ C.Adj p y := by
  obtain ⟨u, v, huv, he⟩ := C.degree p hp
  have hu := h u ((he u).mpr (Or.inl rfl))
  have hv := h v ((he v).mpr (Or.inr rfl))
  rw [he, he]
  rcases hu with rfl | rfl <;> rcases hv with e | e <;> grind

theorem alt {p f x y : Pt} (hf : C.Adj p f) (hfx : f ≠ x) (hfy : f ≠ y) (hxy : x ≠ y)
    (h : ∀ z, C.Adj p z → z = f ∨ z = x ∨ z = y) : C.Adj p x ↔ ¬ C.Adj p y := by
  obtain ⟨u, v, huv, he⟩ := C.degree p (C.mem hf).1
  have hu := h u ((he u).mpr (Or.inl rfl))
  have hv := h v ((he v).mpr (Or.inr rfl))
  have hf' := (he f).mp hf
  rw [he, he]
  clear he h hf
  grind

private theorem gap_cases {i j k : ℕ} {x : Pt} (hj : j < m)
    (hk : k < 6) (ha : C.Adj (gap i j k) x) :
    (x = gap i j ((k + 1) % 6) ∨ x = gap i j ((k + 5) % 6)) ∨
    (i < 2 * n + 2 ∧ (k = 4 ∧ x = cell g i j 1 ∨ k = 3 ∧ x = cell g i j 2)) ∨
    (∃ r, i = r + 1 ∧ (k = 0 ∧ x = cell g r j 33 ∨ k = 1 ∧ x = cell g r j 34)) := by
  have hx := (C.mem ha).2
  have hs := C.short (by omega) ha
  simp only [board, List.mem_append, mem_cells, mem_gaps] at hx
  rcases hx with (hf | ⟨r, hr, s, _, v, hv, rfl⟩) | ⟨r, _, s, _, v, hv, rfl⟩
  · rw [sq_flip] at hs
    exact (Nat.not_lt.mpr hs (frame_gap hf i j k hj hk)).elim
  · obtain ⟨rfl, _, hh⟩ := gap_cell g i j k r s v hk hv hs
    rcases hh with ⟨rfl, hh⟩ | ⟨hh', hh⟩
    · right; left; exact ⟨hr, by rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp⟩
    · right; right; exact ⟨r, hh', by rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp⟩
  · obtain ⟨rfl, rfl⟩ := gap_separated i j k r s v hk hv hs
    have hne : k ≠ v := by rintro rfl; exact C.ne ha rfl
    have hlocal : ∀ k ∈ List.range 6, ∀ v ∈ List.range 6, k ≠ v →
        sq (token.getD k (0, 0)) (token.getD v (0, 0)) ≤ 49 →
        v = (k + 1) % 6 ∨ v = (k + 5) % 6 := by decide
    rw [gap, gap, shift_sq] at hs
    exact Or.inl ((hlocal k (List.mem_range.mpr hk) v (List.mem_range.mpr hv) hne hs).imp
      (congrArg (gap i j)) (congrArg (gap i j)))

private theorem corners {i j : ℕ} (hi : i < 2 * n + 3) (hj : j < m) :
    (C.Adj (gap i j 2) (gap i j 3) ∧ C.Adj (gap i j 2) (gap i j 1)) ∧
    (C.Adj (gap i j 5) (gap i j 0) ∧ C.Adj (gap i j 5) (gap i j 4)) := by
  constructor <;> apply C.force (gap_mem g hi hj (by decide)) <;> intro z hz <;>
    simpa using C.gap_cases hj (by decide) hz

private theorem gap_other {i j k t v : ℕ} (hi : i < 2 * n + 3) (hj : j < m)
    (ht : t < 6) (hv : v < 6) (hne : t ≠ v)
    (hf : C.Adj (gap i j t) (gap i j k)) {r u : ℕ} (hr : r < 2 * n + 2) (hu : u < 36)
    (h : ∀ z, C.Adj (gap i j k) z → z = gap i j t ∨ z = cell g r j u ∨ z = gap i j v) :
    C.Adj (cell g r j u) (gap i j k) ↔ ¬ C.Adj (gap i j k) (gap i j v) := by
  have notin := nongap (Or.inr (cell_mem g hr hj hu))
    (box_mem.mpr (show (i,j).1 < 2 * n + 3 ∧ (i,j).2 < m from ⟨hi,hj⟩))
  have off (w : ℕ) (hw : w < 6) : cell g r j u ≠ gap i j w := fun e =>
    notin (mem_block.mpr ⟨w, hw, e.symm⟩)
  rw [show C.Adj (cell g r j u) (gap i j k) ↔ C.Adj (gap i j k) (cell g r j u) from
    ⟨C.symm, C.symm⟩]
  exact C.alt (C.symm hf) (off t ht).symm (fun e => hne (gap_inj _ _ _ _ ht hv e)) (off v hv) h

theorem upper {i j : ℕ} (hi : i < 2 * n + 2) (hj : j < m) :
    (C.Adj (cell g i j 1) (gap i j 4) ↔ ¬ C.Adj (gap i j 3) (gap i j 4)) ∧
    (C.Adj (cell g i j 2) (gap i j 3) ↔ ¬ C.Adj (gap i j 3) (gap i j 4)) := by
  have hi' : i < 2 * n + 3 := by omega
  have h := C.corners hi' hj
  constructor
  · rw [show C.Adj (gap i j 3) (gap i j 4) ↔ C.Adj (gap i j 4) (gap i j 3) from
      ⟨C.symm, C.symm⟩]
    apply C.gap_other hi' hj (by decide) (by decide) (by decide) h.2.2 hi (by decide)
    intro z hz
    have := C.gap_cases hj (by decide) hz
    simp only [Nat.reduceAdd, Nat.reduceMod] at this; grind
  · apply C.gap_other hi' hj (by decide) (by decide) (by decide) h.1.1 hi (by decide)
    intro z hz
    have := C.gap_cases hj (by decide) hz
    simp only [Nat.reduceAdd, Nat.reduceMod] at this; grind

theorem lower {i j : ℕ} (hi : i < 2 * n + 2) (hj : j < m) :
    (C.Adj (cell g i j 33) (gap (i + 1) j 0) ↔ ¬ C.Adj (gap (i + 1) j 0) (gap (i + 1) j 1)) ∧
    (C.Adj (cell g i j 34) (gap (i + 1) j 1) ↔ ¬ C.Adj (gap (i + 1) j 0) (gap (i + 1) j 1)) := by
  have hi' : i + 1 < 2 * n + 3 := by omega
  have h := C.corners hi' hj
  constructor
  · apply C.gap_other hi' hj (by decide) (by decide) (by decide) h.2.1 hi (by decide)
    intro z hz
    have := C.gap_cases hj (by decide) hz
    simp at this; grind
  · rw [show C.Adj (gap (i + 1) j 0) (gap (i + 1) j 1) ↔
        C.Adj (gap (i + 1) j 1) (gap (i + 1) j 0) from ⟨C.symm, C.symm⟩]
    apply C.gap_other hi' hj (by decide) (by decide) (by decide) h.1.2 hi (by decide)
    intro z hz
    have := C.gap_cases hj (by decide) hz
    simp at this; grind

theorem allocated {i j : ℕ} (hi : i < 2 * n + 3) (hj : j < m) :
    (i < 2 * n + 2 ∧ C.Adj (cell g i j 1) (gap i j 4)) ∨
    (∃ r, i = r + 1 ∧ C.Adj (cell g r j 33) (gap i j 0)) := by
  let t := (i,j)
  have ht : t ∈ boxes n m := box_mem.mpr ⟨hi,hj⟩
  have hp : (18,35) ∈ frame n m := by simp [frame, closure]
  have hout := nongap (g := g) (Or.inl hp) ht
  obtain ⟨⟨p,q⟩, he, ha, hb⟩ := C.exits (· ∈ block t) _ (gap_mem g hi hj (by decide : 0 < 6))
    (mem_block.mpr ⟨0, by decide, rfl⟩) _ (List.mem_append_left _ (List.mem_append_left _ hp)) hout
  change p ∈ block t at ha
  change q ∉ block t at hb
  obtain ⟨k, hk, rfl⟩ := mem_block.mp ha
  have hx : C.Adj (gap i j k) q := Or.inl he
  rcases C.gap_cases hj hk hx with hh | ⟨hr,hh⟩ | ⟨r, e, hh⟩
  · exfalso; apply hb; rw [mem_block]
    rcases hh with rfl | rfl <;> exact ⟨_, Nat.mod_lt _ (by decide : 0 < 6), rfl⟩
  · left; refine ⟨hr, ?_⟩
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact C.symm hx
    · exact (C.upper hr hj).1.mpr ((C.upper hr hj).2.mp (C.symm hx))
  · subst i
    right; refine ⟨r, rfl, ?_⟩
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact C.symm hx
    · have hr : r < 2 * n + 2 := by omega
      exact (C.lower hr hj).1.mpr ((C.lower hr hj).2.mp (C.symm hx))

end Circuit
end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
