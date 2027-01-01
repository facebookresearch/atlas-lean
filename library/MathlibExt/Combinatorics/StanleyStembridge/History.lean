/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.MayaModular
public import MathlibExt.Combinatorics.StanleyStembridge.HessenbergModular

/-!
# Active columns of a tableau history

For a column word, a color of the Maya diagram is active exactly when it occurs in the
half-open index interval from the current threshold to the next entry. Two neighboring
entries can be interchanged without changing this set unless a boundary separates them.
-/

namespace StanleyStembridge.History

variable {n : ℕ}

/-- Occupied sites in the Maya diagram for the half-open time window `[p, q)` in a word of
column indices; site zero is always occupied. -/
@[expose] public def segment (w : Fin n → ℕ) (p q : ℕ) : Finset ℕ :=
  insert 0 ((Finset.univ.filter fun j : Fin n => p ≤ j.val ∧ j.val < q).image w)

/-- Membership in the active set is witnessed by an occurrence in the window or by the origin. -/
public theorem mem_segment {w : Fin n → ℕ} {p q c : ℕ} : c ∈ segment w p q ↔
    c = 0 ∨ ∃ j : Fin n, p ≤ j.val ∧ j.val < q ∧ w j = c := by
  simp [segment, and_assoc]

/-- The origin belongs to every active set. -/
public theorem zero_mem (w : Fin n → ℕ) (p q : ℕ) : 0 ∈ segment w p q :=
  Finset.mem_insert_self ..

/-- Moving the initial boundary of a nonempty window back one step inserts that entry's column. -/
public theorem segment_left (w : Fin n → ℕ) (i : Fin n) {q : ℕ} (h : i.val < q) :
    segment w i q = insert (w i) (segment w (i.val + 1) q) := by
  ext c
  simp only [Finset.mem_insert, mem_segment]
  constructor
  · rintro (rfl | ⟨j, hj, hq, rfl⟩)
    · exact .inr (.inl rfl)
    · rcases eq_or_ne j i with rfl | hn
      · exact .inl rfl
      · have he := Fin.val_ne_of_ne hn
        exact .inr (.inr ⟨j, by omega, hq, rfl⟩)
  · rintro (rfl | rfl | ⟨j, hj, hq, rfl⟩)
    · exact .inr ⟨i, le_rfl, h, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨j, by omega, hq, rfl⟩

/-- Moving the final boundary one step right adds the last entry's column. -/
public theorem segment_right (w : Fin n → ℕ) (i : Fin n) {p : ℕ} (h : p ≤ i.val) :
    segment w p (i.val + 1) = insert (w i) (segment w p i) := by
  ext c
  simp only [Finset.mem_insert, mem_segment]
  constructor
  · rintro (rfl | ⟨j, hj, hq, rfl⟩)
    · exact .inr (.inl rfl)
    · rcases eq_or_ne j i with rfl | hn
      · exact .inl rfl
      · have he := Fin.val_ne_of_ne hn
        exact .inr (.inr ⟨j, hj, by omega, rfl⟩)
  · rintro (rfl | rfl | ⟨j, hj, hq, rfl⟩)
    · exact .inr ⟨i, h, by omega, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨j, hj, by omega, rfl⟩

/-- A swap of consecutive time indices leaves a window unchanged whenever neither boundary
separates the two indices. -/
public theorem segment_swap (w : Fin n → ℕ) {a b : Fin n} (hb : b.val = a.val + 1)
    {p q : ℕ} (hp : p ≠ b.val) (hq : q ≠ b.val) :
    segment (w ∘ Equiv.swap a b) p q = segment w p q := by
  have hwin (i : Fin n) : p ≤ ((Equiv.swap a b) i).val ∧ ((Equiv.swap a b) i).val < q ↔
      p ≤ i.val ∧ i.val < q := by
    simp only [Equiv.swap_apply_def]; split_ifs <;> subst_vars <;> omega
  ext c
  simp only [mem_segment, Function.comp_apply]
  apply or_congr_right
  constructor
  · rintro ⟨i, hi, hi', he⟩
    obtain ⟨h₁, h₂⟩ := (hwin i).mpr ⟨hi, hi'⟩
    exact ⟨_, h₁, h₂, he⟩
  · rintro ⟨i, hi, hi', he⟩
    obtain ⟨h₁, h₂⟩ := (hwin i).mpr ⟨hi, hi'⟩
    exact ⟨_, h₁, h₂, by simpa using he⟩

/-- Product of all successive rational transition weights for a fixed history and cut. -/
@[expose] public def weight (e : Hessenberg n) (w : Fin n → ℕ) : ℚ :=
  ∏ i, Maya.weight (segment w (e.cut i) i) (w i)

/-- The weight of every history is nonnegative. -/
public theorem weight_nonneg (e : Hessenberg n) (w : Fin n → ℕ) : 0 ≤ weight e w :=
  Finset.prod_nonneg fun _ _ => Maya.weight_nonneg (zero_mem ..) _

end StanleyStembridge.History
