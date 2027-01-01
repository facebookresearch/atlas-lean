/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Groups

/-!
# Clicking a group made of one run in each column

On a board `[A ++ X ++ C, A' ++ X' ++ C']` where `X` and `X'` are runs of one color `x` that
share a row (or `X'` is empty), whose other neighbors all have other colors, the group of the
lowest tile of `X` is exactly `X ∪ X'`, and clicking it leaves `[A ++ C, A' ++ C']` (empty columns
removed).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania

section TwoRuns

variable {A X C A' X' C' : List ℕ} {x : ℕ}

-- The positions of the two runs.
def InRuns (A X A' X' : List ℕ) (q : ℕ × ℕ) : Prop :=
  (q.1 = 0 ∧ A.length ≤ q.2 ∧ q.2 < A.length + X.length) ∨
    (q.1 = 1 ∧ A'.length ≤ q.2 ∧ q.2 < A'.length + X'.length)

theorem getElem?_mid {A X C : List ℕ} {x r : ℕ} (hX : ∀ y ∈ X, y = x) (h1 : A.length ≤ r)
    (h2 : r < A.length + X.length) : (A ++ X ++ C)[r]? = some x := by
  rw [List.append_assoc, List.getElem?_append_right h1, List.getElem?_append_left (by omega),
    List.getElem?_eq_getElem (by omega)]
  exact congrArg some (hX _ (List.getElem_mem _))

-- The group of a tile of `X`, when the two runs are cut off from other tiles of their color.
theorem inGroup_twoRuns (hX : ∀ y ∈ X, y = x) (hX' : ∀ y ∈ X', y = x) (hXne : X ≠ [])
    (hbelow : ∀ r, A.length = r + 1 → (A ++ X ++ C)[r]? ≠ some x)
    (habove : (A ++ X ++ C)[A.length + X.length]? ≠ some x)
    (hbelow' : ∀ r, A'.length = r + 1 → (A' ++ X' ++ C')[r]? ≠ some x)
    (habove' : X' ≠ [] → (A' ++ X' ++ C')[A'.length + X'.length]? ≠ some x)
    (hside : ∀ r, A.length ≤ r → r < A.length + X.length →
      ¬(A'.length ≤ r ∧ r < A'.length + X'.length) → (A' ++ X' ++ C')[r]? ≠ some x)
    (hside' : ∀ r, A'.length ≤ r → r < A'.length + X'.length →
      ¬(A.length ≤ r ∧ r < A.length + X.length) → (A ++ X ++ C)[r]? ≠ some x)
    (hover : X' ≠ [] → ∃ r, A.length ≤ r ∧ r < A.length + X.length ∧ A'.length ≤ r ∧
      r < A'.length + X'.length) (q : ℕ × ℕ) :
    InGroup [A ++ X ++ C, A' ++ X' ++ C'] (0, A.length) q ↔ InRuns A X A' X' q := by
  have hXl : 0 < X.length := List.length_pos_of_ne_nil hXne
  refine inGroup_iff_of_closed (G := InRuns A X A' X') (.inl ⟨rfl, le_rfl, by omega⟩)
    (fun q hq => ?_) (closed_two ?_ ?_) q
  · -- reachability
    have hleft : ∀ r, A.length ≤ r → r < A.length + X.length →
        InGroup [A ++ X ++ C, A' ++ X' ++ C'] (0, A.length) (0, r) := fun r h1 h2 => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      exact inGroup_run (B := [A ++ X ++ C, A' ++ X' ++ C']) (c := 0) (x := x) (k := d)
        (fun i hi => by rw [colorAt_two_zero]; exact getElem?_mid hX (by omega) (by omega)) d
        le_rfl
    obtain ⟨c, r⟩ := q
    rcases hq with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact hleft r h1 h2
    · have hne : X' ≠ [] := fun h => by simp [h] at h2; omega
      obtain ⟨r0, a1, a2, a3, a4⟩ := hover hne
      have h0 := hleft r0 a1 a2
      have hc0 : colorAt [A ++ X ++ C, A' ++ X' ++ C'] (0, r0) = some x := by
        rw [colorAt_two_zero]; exact getElem?_mid hX a1 a2
      have hc1 : ∀ r', A'.length ≤ r' → r' < A'.length + X'.length →
          colorAt [A ++ X ++ C, A' ++ X' ++ C'] (1, r') = some x := fun r' b1 b2 => by
        rw [colorAt_two_one]; exact getElem?_mid hX' b1 b2
      have hr0 : InGroup [A ++ X ++ C, A' ++ X' ++ C'] (0, A.length) (1, r0) :=
        h0.trans (inGroup_right hc0 (hc1 r0 a3 a4))
      -- move vertically inside the right run from `r0` to `r`
      rcases Nat.le_total r0 r with hle | hle
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact hr0.trans (inGroup_run (c := 1) (x := x) (k := d)
          (fun i hi => hc1 _ (by omega) (by omega)) d le_rfl)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact hr0.trans (inGroup_symm (inGroup_run (c := 1) (x := x) (k := d)
          (fun i hi => hc1 _ (by omega) (by omega)) d le_rfl))
  · -- vertical closure
    rintro c r hq hc r' hr' he
    rcases hq with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · refine .inl ⟨rfl, ?_, ?_⟩
      · by_contra hlt
        have hr : A.length = r' + 1 := by omega
        have : colorAt [A ++ X ++ C, A' ++ X' ++ C'] (0, r) = some x := by
          rw [colorAt_two_zero]; exact getElem?_mid hX h1 h2
        exact hbelow r' hr (by rw [← colorAt_two_zero _ (A' ++ X' ++ C'), ← he, this])
      · by_contra hlt
        obtain rfl : r' = A.length + X.length := by omega
        have : colorAt [A ++ X ++ C, A' ++ X' ++ C'] (0, r) = some x := by
          rw [colorAt_two_zero]; exact getElem?_mid hX h1 h2
        exact habove (by rw [← colorAt_two_zero _ (A' ++ X' ++ C'), ← he, this])
    · have hne : X' ≠ [] := fun h => by simp [h] at h2; omega
      refine .inr ⟨rfl, ?_, ?_⟩
      · by_contra hlt
        have hr : A'.length = r' + 1 := by omega
        have : colorAt [A ++ X ++ C, A' ++ X' ++ C'] (1, r) = some x := by
          rw [colorAt_two_one]; exact getElem?_mid hX' h1 h2
        exact hbelow' r' hr (by rw [← colorAt_two_one (A ++ X ++ C), ← he, this])
      · by_contra hlt
        obtain rfl : r' = A'.length + X'.length := by omega
        have : colorAt [A ++ X ++ C, A' ++ X' ++ C'] (1, r) = some x := by
          rw [colorAt_two_one]; exact getElem?_mid hX' h1 h2
        exact habove' hne (by rw [← colorAt_two_one (A ++ X ++ C), ← he, this])
  · -- horizontal closure
    intro r he
    constructor
    · rintro (⟨-, h1, h2⟩ | ⟨h, -⟩)
      · by_contra hn
        have hn' : ¬(A'.length ≤ r ∧ r < A'.length + X'.length) := fun h => hn (.inr ⟨rfl, h⟩)
        refine hside r h1 h2 hn' ?_
        rw [← colorAt_two_one (A ++ X ++ C), ← he, colorAt_two_zero]
        exact getElem?_mid hX h1 h2
      · exact absurd h (by omega)
    · rintro (⟨h, -⟩ | ⟨-, h1, h2⟩)
      · exact absurd h (by omega)
      · by_contra hn
        have hn' : ¬(A.length ≤ r ∧ r < A.length + X.length) := fun h => hn (.inl ⟨rfl, h⟩)
        refine hside' r h1 h2 hn' ?_
        rw [← colorAt_two_zero _ (A' ++ X' ++ C'), he, colorAt_two_one]
        exact getElem?_mid hX' h1 h2

-- Clicking the two runs.
theorem move_twoRuns (hX : ∀ y ∈ X, y = x) (hX' : ∀ y ∈ X', y = x) (hXne : X ≠ [])
    (hbelow : ∀ r, A.length = r + 1 → (A ++ X ++ C)[r]? ≠ some x)
    (habove : (A ++ X ++ C)[A.length + X.length]? ≠ some x)
    (hbelow' : ∀ r, A'.length = r + 1 → (A' ++ X' ++ C')[r]? ≠ some x)
    (habove' : X' ≠ [] → (A' ++ X' ++ C')[A'.length + X'.length]? ≠ some x)
    (hside : ∀ r, A.length ≤ r → r < A.length + X.length →
      ¬(A'.length ≤ r ∧ r < A'.length + X'.length) → (A' ++ X' ++ C')[r]? ≠ some x)
    (hside' : ∀ r, A'.length ≤ r → r < A'.length + X'.length →
      ¬(A.length ≤ r ∧ r < A.length + X.length) → (A ++ X ++ C)[r]? ≠ some x)
    (hover : X' ≠ [] → ∃ r, A.length ≤ r ∧ r < A.length + X.length ∧ A'.length ≤ r ∧
      r < A'.length + X'.length) (hsize : 2 ≤ X.length + X'.length) :
    Move [A ++ X ++ C, A' ++ X' ++ C'] ([A ++ C, A' ++ C'].filter fun col => !col.isEmpty) := by
  classical
  have hG := inGroup_twoRuns hX hX' hXne hbelow habove hbelow' habove' hside hside' hover
  have hXl : 0 < X.length := List.length_pos_of_ne_nil hXne
  refine ⟨(0, A.length), ?_, ?_, ?_⟩
  · rw [colorAt_two_zero, getElem?_mid hX le_rfl (by omega)]; rfl
  · by_cases h2 : 2 ≤ X.length
    · exact ⟨(0, A.length + 1), by simp, (hG _).2 (.inl ⟨rfl, by omega, by omega⟩)⟩
    · have hne : 0 < X'.length := by omega
      exact ⟨(1, A'.length), by simp, (hG _).2 (.inr ⟨rfl, le_rfl, by omega⟩)⟩
  · rw [click_two (fun q => decide (InRuns A X A' X' q)) (fun q => by rw [hG q]; simp)]
    congr 2
    · rw [keep_segment A X C (fun r hr => by simp [InRuns]; omega)
        (fun r hr => by simp [InRuns]; omega) (fun r hr => by simp [InRuns])]
    · rw [keep_segment A' X' C' (fun r hr => by simp [InRuns]; omega)
        (fun r hr => by simp [InRuns]; omega) (fun r hr => by simp [InRuns])]

end TwoRuns

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
