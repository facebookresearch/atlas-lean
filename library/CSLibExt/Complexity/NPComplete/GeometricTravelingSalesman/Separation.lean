/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Board
import Mathlib.Tactic.Linarith

/-!
# Separation and contacts in the array

The short edges between tiles join equal horizontal ports. The only distance-seven
contacts with an interface component are vertical.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

theorem sq_flip (p q : Pt) : sq p q = sq q p := by
  unfold sq; rw [Nat.add_comm (p.1 - q.1), Nat.add_comm (p.2 - q.2)]

theorem sq_bound {p q : Pt} {n : ℕ} (h : sq p q ≤ n ^ 2) :
    p.1 ≤ q.1 + n ∧ q.1 ≤ p.1 + n ∧ p.2 ≤ q.2 + n ∧ q.2 ≤ p.2 + n := by
  unfold sq at h
  have hpow (x y : ℕ) (hxy : x ^ 2 + y ^ 2 ≤ n ^ 2) : x ≤ n ∧ y ≤ n := by
    constructor <;> by_contra! <;> nlinarith
  obtain ⟨ha, hb⟩ := hpow _ _ h
  omega

theorem cell_box (g : Grid) (i j k : ℕ) (hk : k < 36) :
    38 * j + 23 ≤ (cell g i j k).1 ∧ (cell g i j k).1 ≤ 38 * j + 55 ∧
    60 * i + 17 ≤ (cell g i j k).2 ∧ (cell g i j k).2 ≤ 60 * i + 53 := by
  have t : ∀ s : Lamp, ∀ k ∈ List.range 36,
      23 ≤ ((tile s).getD k (0, 0)).1 ∧ ((tile s).getD k (0, 0)).1 ≤ 55 ∧
      17 ≤ ((tile s).getD k (0, 0)).2 ∧ ((tile s).getD k (0, 0)).2 ≤ 53 := by
    rintro ⟨_ | _, _ | _⟩ <;> decide +kernel
  simpa [cell, shift] using t (g i j) k (List.mem_range.mpr hk)

theorem cell_left (g : Grid) (i j k : ℕ) (hk : k < 36)
    (hx : (cell g i j k).1 ≤ 38 * j + 24) :
    (k = 12 ∧ cell g i j k = (38 * j + 23, 60 * i + 32)) ∨
    (k = 18 ∧ cell g i j k = (38 * j + 23, 60 * i + 38)) := by
  have t : ∀ s : Lamp, ∀ k ∈ List.range 36, ((tile s).getD k (0, 0)).1 ≤ 24 →
      (k = 12 ∧ (tile s).getD k (0, 0) = (23, 32)) ∨
      (k = 18 ∧ (tile s).getD k (0, 0) = (23, 38)) := by
    rintro ⟨_ | _, _ | _⟩ <;> decide +kernel
  rcases t (g i j) k (List.mem_range.mpr hk) (by simpa [cell, shift] using hx) with
    ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> simp only [cell, he, shift] <;> simp

theorem cell_right (g : Grid) (i j k : ℕ) (hk : k < 36)
    (hx : 38 * j + 54 ≤ (cell g i j k).1) :
    (k = 17 ∧ cell g i j k = (38 * j + 55, 60 * i + 32)) ∨
    (k = 23 ∧ cell g i j k = (38 * j + 55, 60 * i + 38)) := by
  have t : ∀ s : Lamp, ∀ k ∈ List.range 36, 54 ≤ ((tile s).getD k (0, 0)).1 →
      (k = 17 ∧ (tile s).getD k (0, 0) = (55, 32)) ∨
      (k = 23 ∧ (tile s).getD k (0, 0) = (55, 38)) := by
    rintro ⟨_ | _, _ | _⟩ <;> decide +kernel
  rcases t (g i j) k (List.mem_range.mpr hk) (by simpa [cell, shift] using hx) with
    ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> simp only [cell, he, shift] <;> simp

theorem gap_box (i j k : ℕ) (hk : k < 6) :
    38 * j + 33 ≤ (gap i j k).1 ∧ (gap i j k).1 ≤ 38 * j + 45 ∧
    60 * i ≤ (gap i j k).2 ∧ (gap i j k).2 ≤ 60 * i + 10 := by
  have t : ∀ k ∈ List.range 6, 33 ≤ (token.getD k (0, 0)).1 ∧
      (token.getD k (0, 0)).1 ≤ 45 ∧ (token.getD k (0, 0)).2 ≤ 10 := by decide
  simpa [gap, shift] using t k (List.mem_range.mpr hk)

theorem gap_separated (i j k r s v : ℕ) (hk : k < 6) (hv : v < 6)
    (h : sq (gap i j k) (gap r s v) ≤ 49) : i = r ∧ j = s := by
  have a := gap_box i j k hk
  have b := gap_box r s v hv
  have c := sq_bound (n := 7) h
  omega

theorem cell_separated (g : Grid) (i j k r s v : ℕ) (hk : k < 36) (hv : v < 36)
    (h : sq (cell g i j k) (cell g r s v) ≤ 36) :
    i = r ∧ (j = s ∨ (j + 1 = s ∧ (k = 17 ∧ v = 12 ∨ k = 23 ∧ v = 18) ∧
      sq (cell g i j k) (cell g r s v) = 36) ∨ (s + 1 = j ∧
      (v = 17 ∧ k = 12 ∨ v = 23 ∧ k = 18) ∧ sq (cell g i j k) (cell g r s v) = 36)) := by
  have a := cell_box g i j k hk
  have b := cell_box g r s v hv
  have c := sq_bound (n := 6) h
  have e : i = r := by omega
  subst r
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j s with hj | hj | hj
  · have e : j + 1 = s := by omega
    subst s
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rcases cell_right g i j k hk (by omega) with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;>
      rcases cell_left g i (j + 1) v hv (by omega) with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ <;>
      simp [h₁, h₂, sq, Nat.mul_add, Nat.add_assoc, Nat.add_sub_add_left] at h ⊢
  · exact Or.inl hj
  · have e : s + 1 = j := by omega
    subst j
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    rcases cell_right g i s v hv (by omega) with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;>
      rcases cell_left g i (s + 1) k hk (by omega) with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ <;>
      simp [h₁, h₂, sq, Nat.mul_add, Nat.add_assoc, Nat.add_sub_add_left] at h ⊢

theorem gap_cell (g : Grid) (i j k r s v : ℕ) (hk : k < 6) (hv : v < 36)
    (h : sq (gap i j k) (cell g r s v) ≤ 49) :
    j = s ∧ sq (gap i j k) (cell g r s v) = 49 ∧
    ((i = r ∧ (k = 4 ∧ v = 1 ∨ k = 3 ∧ v = 2)) ∨
      (i = r + 1 ∧ (k = 0 ∧ v = 33 ∨ k = 1 ∧ v = 34))) := by
  have a := gap_box i j k hk
  have b := cell_box g r s v hv
  have c := sq_bound (n := 7) h
  have e : j = s := by omega
  subst s
  refine ⟨rfl, ?_⟩
  have et : i = r ∨ i = r + 1 := by omega
  have t : ∀ b : Lamp, ∀ k ∈ List.range 6, ∀ v ∈ List.range 36,
      let Q := (tile b).getD v (0, 0)
      let P := token.getD k (0, 0)
      (sq P Q ≤ 49 → sq P Q = 49 ∧ (k = 4 ∧ v = 1 ∨ k = 3 ∧ v = 2)) ∧
      (sq (shift 1 0 P) Q ≤ 49 → sq (shift 1 0 P) Q = 49 ∧
        (k = 0 ∧ v = 33 ∨ k = 1 ∧ v = 34)) := by
    rintro ⟨_ | _, _ | _⟩ <;> decide +kernel
  specialize t (g r j) k (List.mem_range.mpr hk) v (List.mem_range.mpr hv)
  rcases et with rfl | rfl
  · simp only [gap, cell, shift_sq] at h ⊢
    exact ⟨(t.1 h).1, Or.inl ⟨trivial, (t.1 h).2⟩⟩
  · have he : gap (r + 1) j k = shift r j (shift 1 0 (token.getD k (0, 0))) := by
      simp [gap, shift, Nat.mul_add, Nat.add_assoc]
    simp only [he, cell, shift_sq] at h ⊢
    exact ⟨(t.2 h).1, Or.inr ⟨trivial, (t.2 h).2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
