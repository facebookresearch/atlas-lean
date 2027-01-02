/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaDefs

/-!
# Groups and clicks on a board

`keep L m` is what is left of the column `L` when the tiles in the rows `r` with `m r = false` go.
A connected set of tiles that is closed under adjacency of equal colors is a group, and
`click_two` gives the board after such a group of a two-column board is clicked.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania

/- The entries of `L` at the indices `r` with `m r = true`, in order. -/
def keep (L : List ℕ) (m : ℕ → Bool) : List ℕ :=
  ((List.range L.length).filter m).map fun r => L.getD r 0

theorem keep_nil (m : ℕ → Bool) : keep [] m = [] := rfl

theorem keep_append (A C : List ℕ) (m : ℕ → Bool) :
    keep (A ++ C) m = keep A m ++ keep C fun r => m (A.length + r) := by
  unfold keep
  rw [List.length_append, List.range_add, List.filter_append, List.map_append]
  congr 1
  · refine List.map_congr_left fun r hr => ?_
    have := List.mem_range.1 (List.mem_of_mem_filter hr)
    rw [List.getD_append _ _ _ _ this]
  · rw [List.filter_map, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    simp only [Function.comp_apply]
    have := List.mem_range.1 (List.mem_of_mem_filter hr)
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega

theorem keep_all (L : List ℕ) {m : ℕ → Bool} (h : ∀ r < L.length, m r = true) : keep L m = L := by
  unfold keep
  rw [List.filter_eq_self.2 fun r hr => h r (List.mem_range.1 hr)]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getElem?_eq_getElem h₂]

theorem keep_none (L : List ℕ) {m : ℕ → Bool} (h : ∀ r < L.length, m r = false) :
    keep L m = [] := by
  unfold keep
  rw [List.filter_eq_nil_iff.2 fun r hr => by simp [h r (List.mem_range.1 hr)]]
  rfl

theorem keep_congr {L : List ℕ} {m m' : ℕ → Bool} (h : ∀ r < L.length, m r = m' r) :
    keep L m = keep L m' := by
  unfold keep
  congr 1
  exact List.filter_congr fun r hr => h r (List.mem_range.1 hr)

/- Removing one segment from a column with a mask. -/
theorem keep_segment (A X C : List ℕ) {m : ℕ → Bool}
    (hA : ∀ r < A.length, m r = true)
    (hX : ∀ r < X.length, m (A.length + r) = false)
    (hC : ∀ r < C.length, m (A.length + X.length + r) = true) :
    keep (A ++ X ++ C) m = A ++ C := by
  rw [keep_append, keep_append, keep_all A hA, keep_none X (fun r hr => by simpa using hX r hr),
    keep_all C (fun r hr => by simpa using hC r hr)]
  simp

theorem keep_single (a : ℕ) (m : ℕ → Bool) : keep [a] m = if m 0 then [a] else [] := by
  cases h : m 0 <;> simp [keep, h, List.range_succ]

theorem keep_snoc (X : List ℕ) (a : ℕ) (m : ℕ → Bool) :
    keep (X ++ [a]) m = keep X m ++ if m X.length then [a] else [] := by
  rw [keep_append, keep_single]
  simp

/- A group is computed by a set containing the clicked block, reached from it, and closed under
same-color adjacency. -/
theorem inGroup_iff_of_closed {B : Board} {p : ℕ × ℕ} {G : ℕ × ℕ → Prop} (hp : G p)
    (hreach : ∀ q, G q → InGroup B p q)
    (hclosed : ∀ q q', G q → SameColorAdj B q q' → G q') (q : ℕ × ℕ) :
    InGroup B p q ↔ G q := by
  refine ⟨fun h => ?_, hreach q⟩
  induction h with
  | refl => exact hp
  | tail _ hbc ih => exact hclosed _ _ ih hbc

/- The board after a click, when the group is given by a decidable predicate. -/
theorem click_eq_of_group {B : Board} {p : ℕ × ℕ} (G : ℕ × ℕ → Bool)
    (hG : ∀ q, InGroup B p q ↔ G q = true) :
    click B p = ((List.range B.length).map fun c =>
      keep (B.getD c []) fun r => !G (c, r)).filter fun col => !col.isEmpty := by
  unfold click keep
  congr 1
  refine List.map_congr_left fun c _ => ?_
  congr 1
  refine List.filter_congr fun r _ => ?_
  simp [hG]

/- The board after a click on a board of two columns. -/
theorem click_two {L R : List ℕ} {p : ℕ × ℕ} (G : ℕ × ℕ → Bool)
    (hG : ∀ q, InGroup [L, R] p q ↔ G q = true) :
    click [L, R] p = [keep L fun r => !G (0, r), keep R fun r => !G (1, r)].filter
      fun col => !col.isEmpty := by
  rw [click_eq_of_group G hG]
  rfl

/- The board after a click on a board of one column. -/
theorem click_one {L : List ℕ} {p : ℕ × ℕ} (G : ℕ × ℕ → Bool)
    (hG : ∀ q, InGroup [L] p q ↔ G q = true) :
    click [L] p = [keep L fun r => !G (0, r)].filter fun col => !col.isEmpty := by
  rw [click_eq_of_group G hG]
  rfl

theorem colorAt_two_zero (L R : List ℕ) (r : ℕ) : colorAt [L, R] (0, r) = L[r]? := rfl
theorem colorAt_two_one (L R : List ℕ) (r : ℕ) : colorAt [L, R] (1, r) = R[r]? := rfl
theorem colorAt_two_ge (L R : List ℕ) (c r : ℕ) : colorAt [L, R] (c + 2, r) = none := rfl

/- Two blocks of one column in consecutive rows with the same color are in one group. -/
theorem inGroup_up {B : Board} {c r : ℕ} {x : ℕ} (h₁ : colorAt B (c, r) = some x)
    (h₂ : colorAt B (c, r + 1) = some x) : InGroup B (c, r) (c, r + 1) :=
  .single ⟨by simp [h₁], by rw [h₁, h₂], .inl ⟨rfl, .inl rfl⟩⟩

/- Two blocks of one row in consecutive columns with the same color are in one group. -/
theorem inGroup_right {B : Board} {c r : ℕ} {x : ℕ} (h₁ : colorAt B (c, r) = some x)
    (h₂ : colorAt B (c + 1, r) = some x) : InGroup B (c, r) (c + 1, r) :=
  .single ⟨by simp [h₁], by rw [h₁, h₂], .inr ⟨rfl, .inl rfl⟩⟩

/- Groups are symmetric. -/
theorem inGroup_symm {B : Board} {p q : ℕ × ℕ} (h : InGroup B p q) : InGroup B q p := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨hs, he, hadj⟩ := hbc
    refine .head ⟨by rw [← he]; exact hs, he.symm, ?_⟩ ih
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact .inl ⟨h1.symm, .inr h2⟩
    · exact .inl ⟨h1.symm, .inl h2⟩
    · exact .inr ⟨h1.symm, .inr h2⟩
    · exact .inr ⟨h1.symm, .inl h2⟩

/- A run of one color in one column lies in one group. -/
theorem inGroup_run {B : Board} {c r k : ℕ} {x : ℕ}
    (h : ∀ j ≤ k, colorAt B (c, r + j) = some x) : ∀ j ≤ k, InGroup B (c, r) (c, r + j) := by
  intro j hj
  induction j with
  | zero => exact .refl
  | succ j ih =>
    exact (ih (by omega)).trans (inGroup_up (h j (by omega)) (h (j + 1) hj))

/- A set of blocks of a two-column board is closed under same-color adjacency when it is closed
under same-color neighbors in a column and in a row. -/
theorem closed_two {L R : List ℕ} {G : ℕ × ℕ → Prop}
    (hvert : ∀ c r, G (c, r) → c ≤ 1 → ∀ r', (r + 1 = r' ∨ r' + 1 = r) →
      colorAt [L, R] (c, r) = colorAt [L, R] (c, r') → G (c, r'))
    (hhor : ∀ r, colorAt [L, R] (0, r) = colorAt [L, R] (1, r) →
      (G (0, r) → G (1, r)) ∧ (G (1, r) → G (0, r))) :
    ∀ q q', G q → SameColorAdj [L, R] q q' → G q' := by
  rintro ⟨c, r⟩ ⟨c', r'⟩ hq ⟨hs, he, hadj⟩
  have hc : c ≤ 1 := by
    rcases c with _ | _ | c
    · omega
    · omega
    · simp [colorAt] at hs
  have hc' : c' ≤ 1 := by
    rcases c' with _ | _ | c'
    · omega
    · omega
    · rw [he] at hs
      simp [colorAt] at hs
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1
    exact hvert c r hq hc r' (h2.imp id id) he
  · simp only at h1 h2
    subst h1
    rcases h2 with h2 | h2
    · obtain rfl : c = 0 := by omega
      obtain rfl : c' = 1 := by omega
      exact (hhor r he).1 hq
    · obtain rfl : c' = 0 := by omega
      obtain rfl : c = 1 := by omega
      exact (hhor r he.symm).2 hq

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
