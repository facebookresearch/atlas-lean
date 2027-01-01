/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Mesh
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# From dual balance to signed cell boundaries

Transfer an eastward dual flow to the northward primal edge and the negative of a
northward flow to the eastward edge. The resulting boundary sum is the divergence at the
cell. A common weak sign already suffices for balance because interior links cancel.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid

open Finset

/-- The counterclockwise sum along the four links of the cell with lower left corner `(x,y)`. -/
def curl (f : Link → ℤ) (x y : ℕ) : ℤ :=
  f (x, y, false) + f (x + 1, y, true) - f (x, y + 1, false) - f (x, y, true)

/-- The interior cells after omitting a two-cell collar. -/
def Core (n x y : ℕ) : Prop := 2 ≤ x ∧ 2 ≤ y ∧ x + 2 < n ∧ y + 2 < n

variable {d : Grid} {e : Link} {x y w : ℕ}

/-- The top edge of cell `(x,y)` detects magnitude `w` exactly when the grid lists a
northward record of that magnitude starting at the cell. -/
theorem hit_top (d : Grid) (x y w : ℕ) :
    hit d (x, y + 1, false) w = true ↔ (x, y, true, w) ∈ d.2 := by
  rw [hit, List.any_eq_true]
  simp only [Prod.exists, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
    Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨i, j, b, k, m, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact m
  · exact fun h => ⟨x, y, true, w, h, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

/-- The right edge of cell `(x,y)` detects magnitude `w` exactly when the grid lists an
eastward record of that magnitude starting at the cell. -/
theorem hit_right (d : Grid) (x y w : ℕ) :
    hit d (x + 1, y, true) w = true ↔ (x, y, false, w) ∈ d.2 := by
  rw [hit, List.any_eq_true]
  simp only [Prod.exists, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨i, j, b, k, m, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    exact m
  · exact fun h => ⟨x, y, false, w, h, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

/-- Bottom and left frame edges have no crossing dual record. -/
theorem axes (d : Grid) (x y : ℕ) : sizeAt d (x, 0, false) = 0 ∧ sizeAt d (0, y, true) = 0 := by
  simp [sizeAt, hit, List.any_eq_true]

/-- On a valid grid of side length `n`, each starting coordinate `i` of a primal link
with nonzero decoration satisfies `3 ≤ i` and `i + 3 < n`. -/
theorem padded (h : Valid d) (ne : sizeAt d e ≠ 0) :
    3 ≤ e.1 ∧ 3 ≤ e.2.1 ∧ e.1 + 3 < d.1.length ∧ e.2.1 + 3 < d.1.length := by
  have recd : ∃ w, hit d e w = true := by
    unfold sizeAt at ne
    split_ifs at ne with a b
    · exact ⟨1, a⟩
    · exact ⟨2, b⟩
    · contradiction
  obtain ⟨w, hw⟩ := recd
  rw [hit, List.any_eq_true] at hw
  obtain ⟨⟨i, j, b, k⟩, m, hw⟩ := hw
  have := h.2.1 _ _ _ _ m
  split at hw <;> simp at hw <;> omega

private def across (x y : ℕ) (b : Bool) : Link :=
  if b then (x, y + 1, false) else (x + 1, y, true)

private theorem magnitude (h : Valid d) (x y : ℕ) (b : Bool) :
    (∀ w, (x, y, b, w) ∈ d.2 → sizeAt d (across x y b) = w) ∧
    (sizeAt d (across x y b) ≠ 0 → ∃ w, (x, y, b, w) ∈ d.2) := by
  have eq (w) : hit d (across x y b) w = true ↔ (x, y, b, w) ∈ d.2 := by
    cases b
    · exact hit_right d x y w
    · exact hit_top d x y w
  simp only [sizeAt, eq]
  split_ifs with a k
  · exact ⟨fun w m => h.2.2 _ _ _ _ _ a m, fun _ => ⟨1, a⟩⟩
  · exact ⟨fun w m => h.2.2 _ _ _ _ _ k m, fun _ => ⟨2, k⟩⟩
  · refine ⟨fun w m => ?_, fun n => (n rfl).elim⟩
    have := (h.2.1 _ _ _ _ m).2.2.2.2
    grind

/-- Balance of a valid dual grid is equivalent to choosing signs on the primal links
of exactly the prescribed magnitudes and with zero sum around every cell. -/
theorem balanced_iff (h : Valid d) : Balanced d ↔ ∃ f : Link → ℤ,
    (∀ e, (f e).natAbs = sizeAt d e) ∧ ∀ x y, curl f x y = 0 := by
  constructor
  · rintro ⟨g, mag, supp, div⟩
    have eq (x y : ℕ) (b : Bool) : (g x y b).natAbs = sizeAt d (across x y b) := by
      obtain ⟨u, v⟩ := magnitude h x y b
      by_cases a : ∃ w, (x, y, b, w) ∈ d.2
      · obtain ⟨w, m⟩ := a
        exact (mag _ _ _ _ m).trans (u w m).symm
      · rw [of_not_not (mt (supp x y b) a), of_not_not (mt v a)]; rfl
    let f (e : Link) := if e.2.2 then
        (if e.1 = 0 then 0 else g (e.1 - 1) e.2.1 false)
      else if e.2.1 = 0 then 0 else -g e.1 (e.2.1 - 1) true
    refine ⟨f, ?_, ?_⟩
    · rintro ⟨x, y, b⟩
      cases b
      · cases y with
        | zero => simpa [f] using (axes d x 0).1.symm
        | succ y => simpa [f, across] using eq x y true
      · cases x with
        | zero => simpa [f] using (axes d 0 y).2.symm
        | succ x => simpa [f, across] using eq x y false
    · intro x y
      have := div x y
      simp [curl, f]
      split_ifs at * <;> omega
  · rintro ⟨f, hf, zero⟩
    let g (x y : ℕ) (b : Bool) := if b then -f (x, y + 1, false) else f (x + 1, y, true)
    have eq (x y b) : (g x y b).natAbs = sizeAt d (across x y b) := by
      cases b <;> simp [g, across, hf]
    refine ⟨g, fun x y b w m => (eq _ _ _).trans ((magnitude h x y b).1 w m), ?_, ?_⟩
    · intro x y b n
      apply (magnitude h x y b).2
      rw [← eq]
      exact mt Int.natAbs_eq_zero.mp n
    · intro x y
      have := zero x y
      have left : f (0, y, true) = 0 := Int.natAbs_eq_zero.mp ((hf _).trans (axes d x y).2)
      have bot : f (x, 0, false) = 0 := Int.natAbs_eq_zero.mp ((hf _).trans (axes d x y).1)
      unfold curl at this
      cases x <;> cases y <;> simp [g] at * <;> omega

/-- A valid grid admits a balanced signing if a primal signing of the prescribed
magnitudes has nonpositive counterclockwise sum on every core cell. -/
theorem balance_of_nonpos (h : Valid d) {f : Link → ℤ}
    (hf : ∀ e, (f e).natAbs = sizeAt d e)
    (le : ∀ x y, Core d.1.length x y → curl f x y ≤ 0) : Balanced d := by
  let n := d.1.length
  have pad (x y : ℕ) (b : Bool) (nz : f (x, y, b) ≠ 0) :
      3 ≤ x ∧ 3 ≤ y ∧ x + 3 < n ∧ y + 3 < n :=
    padded h (fun e => nz (Int.natAbs_eq_zero.mp ((hf _).trans e)))
  have off (x y) (hn : ¬ Core n x y) : curl f x y = 0 := by
    have := pad x y false
    have := pad x y true
    have := pad (x + 1) y true
    have := pad x (y + 1) false
    unfold curl
    unfold Core at hn
    omega
  have all (x y) : curl f x y ≤ 0 := by
    by_cases m : Core n x y
    · exact le x y m
    · exact (off x y m).le
  have sum : ∑ x ∈ range n, ∑ y ∈ range n, curl f x y = 0 := by
    have form (x y) : curl f x y = (f (x + 1, y, true) - f (x, y, true)) -
        (f (x, y + 1, false) - f (x, y, false)) := by unfold curl; omega
    simp_rw [form, sum_sub_distrib]
    have hor (y) : (∑ x ∈ range n, f (x + 1, y, true)) - ∑ x ∈ range n, f (x, y, true) = 0 := by
      rw [← sum_sub_distrib, sum_range_sub (fun i => f (i, y, true))]
      have := pad n y true
      have := pad 0 y true
      omega
    have ver (x) : (∑ y ∈ range n, f (x, y + 1, false)) - ∑ y ∈ range n, f (x, y, false) = 0 := by
      rw [← sum_sub_distrib, sum_range_sub (fun i => f (x, i, false))]
      have := pad x n false
      have := pad x 0 false
      omega
    rw [sum_comm (f := fun x y => f (x + 1, y, true)), sum_comm (f := fun x y => f (x, y, true)),
      ← sum_sub_distrib, ← sum_sub_distrib (fun x => ∑ y ∈ range n, f (x, y + 1, false))]
    simp [hor, ver]
  refine (balanced_iff h).mpr ⟨f, hf, fun x y => ?_⟩
  by_cases m : Core n x y
  · have row (i : ℕ) (_ : i ∈ range n) : ∑ j ∈ range n, curl f i j ≤ ∑ _j ∈ range n, (0 : ℤ) :=
      sum_le_sum fun j _ => all i j
    have a := (sum_eq_sum_iff_of_le row).mp (by simpa using sum) x (mem_range.mpr (by
      unfold Core at m; omega))
    exact (sum_eq_sum_iff_of_le (s := range n) (g := fun _ => 0) (fun j _ => all x j)).mp a y
      (mem_range.mpr (by unfold Core at m; omega))
  · exact off x y m

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
