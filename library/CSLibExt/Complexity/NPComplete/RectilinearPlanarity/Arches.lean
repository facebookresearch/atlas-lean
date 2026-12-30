/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BlockFlow
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.GateFlow

/-!
# Closing the ends of the variable columns

At both ends a unit horizontal path turns at the corresponding variable column. The
paths are nested in order of column index. When the names fit and all gates hold, the
flow is conserved throughout the right half.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

variable {c y : ℕ} {gs : List Gate} {a : ℕ → Bool}

private theorem below (x : ℕ) (gs : List Gate) (a : ℕ → Bool) (hy : y ≤ c + 3) :
    wireV c gs a x y = if x < c ∧ c + 3 ≤ y + x then spin (a x) else 0 := by
  rcases hy.eq_or_lt with rfl | h
  · simpa [rowBase] using (wire_start c x a (gs := gs) (i := 0) (Nat.zero_le _))
  · simp [wireV,h]

private theorem low_arch (x : ℕ) (gs : List Gate) (a : ℕ → Bool) (hy : y < c + 3) :
    wireV c gs a x y + wireH c gs a x y =
      wireV c gs a x (y + 1) + wireH c gs a (x + 1) y := by
  rw [below x gs a hy.le, below x gs a (show y + 1 ≤ c + 3 from hy)]
  simp only [wireH, ite_eq_left hy]
  by_cases e : y + x = c + 2
  · rw [show c + 2 - y = x by omega]
    split_ifs <;> omega
  · split_ifs <;> omega

private theorem high_arch (x : ℕ) (a : ℕ → Bool) (hy : rowBase c gs.length ≤ y) :
    wireV c gs a x y + wireH c gs a x y =
      wireV c gs a x (y + 1) + wireH c gs a (x + 1) y := by
  have h : c + 3 ≤ y := by unfold rowBase at hy; omega
  simp only [wireV, wireH, ite_eq_right h.not_gt, ite_eq_right (show ¬ y + 1 < c + 3 by omega),
    ite_eq_left hy, ite_eq_left (show rowBase c gs.length ≤ y + 1 by omega)]
  by_cases e : y = rowBase c gs.length + x
  · rw [show y - rowBase c gs.length = x by omega]
    split_ifs <;> omega
  · split_ifs <;> omega

/-- If all gate names fit and the assignment solves every gate, then
the prescribed flow is conserved everywhere on the right half. -/
theorem wire_conserve (hg : Bounded c gs) (ha : ∀ g ∈ gs, Gate.holds g a) (x y : ℕ) :
    wireV c gs a x y + wireH c gs a x y =
      wireV c gs a x (y + 1) + wireH c gs a (x + 1) y := by
  by_cases hb : y < c + 3
  · exact low_arch _ _ _ hb
  by_cases ht : rowBase c gs.length ≤ y
  · exact high_arch _ _ ht
  let i := (y - (c + 3)) / 12
  let r := (y - (c + 3)) % 12
  have hi : i < gs.length := by unfold rowBase at ht; unfold i; omega
  have hr : r < 12 := Nat.mod_lt _ (by decide)
  have he : y = rowBase c i + r := by unfold rowBase i r; omega
  have hm := List.getElem_mem (l := gs) hi
  have hf : FitsGate c gs[i] := hg _ hm
  rw [he, Nat.add_assoc, wire_vertical c _ _ hi hr.le, wire_horizontal _ _ _ hi hr,
    wire_vertical c _ _ hi (show r + 1 ≤ 12 from hr), wire_horizontal _ _ _ hi hr]
  exact hf.conserve (ha _ hm) x hr

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
