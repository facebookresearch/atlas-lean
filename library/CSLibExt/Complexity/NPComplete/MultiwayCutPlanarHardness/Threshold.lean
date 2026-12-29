/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Interactions
import Mathlib.Tactic.Linarith

/-! # Charging boundary tests to their adjacent tiles

A defective tile pays at least sixteen extra units. Each horizontal, vertical, or top test
can save at most three for each defective endpoint. Even allowing both vertical neighbors of a
top tile in the estimate, at most five tests charge the same tile.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

open Finset

private theorem adjacent_bound {n k : ℕ} {a d : ℕ → ℕ}
    (h : ∀ i, i + 1 < n → k ≤ a i + 3 * d i + 3 * d (i + 1)) :
    (n - 1) * k ≤ (∑ i ∈ range (n - 1), a i) + 6 * ∑ i ∈ range n, d i := by
  cases n with
  | zero => simp
  | succ n =>
    have hh := sum_le_sum (s := range n) (f := fun _ => k)
      (g := fun i => a i + 3 * d i + 3 * d (i + 1))
      (fun i hi => h i (Nat.succ_lt_succ (mem_range.mp hi)))
    rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum] at hh
    have hx := sum_range_succ d n
    have hy := sum_range_succ' d n
    rw [Nat.add_sub_cancel]
    omega

private theorem top_bound {n : ℕ} {t d : ℕ → ℕ}
    (h : ∀ i < n, 515 ≤ t i + 3 * d (2 * i) + 3 * d (2 * i + 1)) :
    n * 515 ≤ (∑ i ∈ range n, t i) + 3 * ∑ i ∈ range (2 * n), d i := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h₁ := ih fun i hi => h i (by omega)
    have h₂ := h k (by omega)
    rw [sum_range_succ, Nat.mul_succ 2 k, show 2 * k + 2 = 2 * k + 1 + 1 from rfl,
      sum_range_succ d, sum_range_succ d]
    linarith only [h₁, h₂]

/-- Sum of a cost over the rectangle with `r` rows and `c` columns. -/
def rect (r c : ℕ) (a : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ range r, ∑ j ∈ range c, a i j

private theorem rect_le {m n : ℕ} {a b : ℕ → ℕ → ℕ}
    (h : ∀ i < m, ∀ j < n, a i j ≤ b i j) : rect m n a ≤ rect m n b :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => h i (mem_range.mp hi) j (mem_range.mp hj)

private theorem rect_tight {m n : ℕ} {a b : ℕ → ℕ → ℕ}
    (h : ∀ i < m, ∀ j < n, a i j ≤ b i j) (he : rect m n a = rect m n b) :
    ∀ i < m, ∀ j < n, a i j = b i j := by
  have hb (i : ℕ) (hi : i ∈ range m) (j : ℕ) (hj : j ∈ range n) :=
    h i (mem_range.mp hi) j (mem_range.mp hj)
  have eq := (sum_eq_sum_iff_of_le (s := range m) (f := fun i => ∑ j ∈ range n, a i j)
    (g := fun i => ∑ j ∈ range n, b i j) (fun i hi => sum_le_sum (hb i hi))).mp he
  intro i hi j hj
  exact (sum_eq_sum_iff_of_le (hb i (mem_range.mpr hi))).mp (eq i (mem_range.mpr hi))
    j (mem_range.mpr hj)

/-- The five families of charges, with horizontal and vertical links indexed by the earlier
endpoint and top links indexed by the variable. -/
def total (m n : ℕ) (w : ℕ → ℕ → ℕ) (ends : ℕ → ℕ) (h v : ℕ → ℕ → ℕ) (t : ℕ → ℕ) :=
  rect m (2 * n) w + (∑ i ∈ range m, ends i) + rect m (2 * n - 1) h +
    rect (m - 1) (2 * n) v + ∑ i ∈ range n, t i

private theorem rect_const (m n k : ℕ) : rect m n (fun _ _ => k) = m * (n * k) := by
  simp [rect]

/-- On an `m` by `2 * n` array with `m > 0`, suppose each tile costs at least its baseline `a`
plus 16 per unit of defect `d`. Suppose adding three times the sum of the endpoint defects
brings each horizontal and vertical link charge to at least 2 and each top-row pair charge
(columns `2 * j` and `2 * j + 1` for `j < n`) to at least 515. If the total including row ends
is at most the sum of the tile baselines and link bounds, all defects and end charges vanish,
each tile costs its baseline and every link, including each top pair, attains its bound. -/
theorem threshold {m n : ℕ} (hm : 0 < m) (d a w : ℕ → ℕ → ℕ) (e : ℕ → ℕ)
    (h v : ℕ → ℕ → ℕ) (t : ℕ → ℕ)
    (hw : ∀ i < m, ∀ j < 2 * n, a i j + 16 * d i j ≤ w i j)
    (hh : ∀ i < m, ∀ j, j + 1 < 2 * n → 2 ≤ h i j + 3 * d i j + 3 * d i (j + 1))
    (hv : ∀ i, i + 1 < m → ∀ j < 2 * n, 2 ≤ v i j + 3 * d i j + 3 * d (i + 1) j)
    (ht : ∀ j < n, 515 ≤ t j + 3 * d 0 (2 * j) + 3 * d 0 (2 * j + 1))
    (hc : total m n w e h v t ≤ rect m (2 * n) a + m * ((2 * n - 1) * 2) +
      (m - 1) * (2 * n * 2) + n * 515) :
    (∀ i < m, ∀ j < 2 * n, d i j = 0 ∧ a i j = w i j) ∧ (∀ i < m, e i = 0) ∧
    (∀ i < m, ∀ j, j + 1 < 2 * n → h i j = 2) ∧
    (∀ i, i + 1 < m → ∀ j < 2 * n, v i j = 2) ∧ (∀ j < n, t j = 515) := by
  have lw : rect m (2 * n) a + 16 * rect m (2 * n) d ≤ rect m (2 * n) w := by
    have hw' := rect_le (m := m) (n := 2 * n) (a := fun i j => a i j + 16 * d i j) (b := w) hw
    simpa only [rect, sum_add_distrib, ← mul_sum] using hw'
  have lh : m * ((2 * n - 1) * 2) ≤ rect m (2 * n - 1) h + 6 * rect m (2 * n) d := by
    have aux := sum_le_sum (s := range m) (f := fun _ => (2 * n - 1) * 2)
      (g := fun i => (∑ j ∈ range (2 * n - 1), h i j) + 6 * ∑ j ∈ range (2 * n), d i j)
      (fun i hi => adjacent_bound (hh i (mem_range.mp hi)))
    simpa only [rect, sum_const, card_range, smul_eq_mul, sum_add_distrib, ← mul_sum] using aux
  have lv : (m - 1) * (2 * n * 2) ≤ rect (m - 1) (2 * n) v + 6 * rect m (2 * n) d := by
    apply adjacent_bound (a := fun i => ∑ j ∈ range (2 * n), v i j)
      (d := fun i => ∑ j ∈ range (2 * n), d i j)
    intro i hi
    have aux := sum_le_sum (s := range (2 * n)) (f := fun _ => 2)
      (g := fun j => v i j + 3 * d i j + 3 * d (i + 1) j)
      (fun j hj => hv i hi j (mem_range.mp hj))
    simpa only [sum_const, card_range, smul_eq_mul, sum_add_distrib, ← mul_sum] using aux
  have lt := top_bound (n := n) (d := d 0) (t := t) ht
  have lz : (∑ j ∈ range (2 * n), d 0 j) ≤ rect m (2 * n) d :=
    single_le_sum (f := fun i => ∑ j ∈ range (2 * n), d i j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hm)
  unfold total at hc
  have dz : ∀ i < m, ∀ j < 2 * n, d i j = 0 := by
    have heq : rect m (2 * n) (fun _ _ => 0) = rect m (2 * n) d := by
      rw [rect_const]; omega
    exact fun i hi j hj => (rect_tight (fun _ _ _ _ => Nat.zero_le _) heq i hi j hj).symm
  refine ⟨fun i hi j hj => ⟨dz i hi j hj, ?_⟩, ?_, ?_, ?_, ?_⟩
  · apply rect_tight (m := m) (n := 2 * n) (a := a) (b := w) _ (by omega) i hi j hj
    exact fun r hr c hc => (Nat.le_add_right _ _).trans (hw r hr c hc)
  · intro i hi
    have he : e i ≤ ∑ i ∈ range m, e i :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  · intro i hi j hj
    have eq : rect m (2 * n - 1) (fun _ _ => 2) = rect m (2 * n - 1) h := by rw [rect_const]; omega
    symm
    refine rect_tight ?_ eq i hi j (by omega)
    intro r hr c hcc
    simpa only [dz r hr c (by omega), dz r hr (c+1) (by omega), mul_zero, add_zero] using
      hh r hr c (by omega)
  · intro i hi j hj
    have eq : rect (m - 1) (2 * n) (fun _ _ => 2) = rect (m - 1) (2 * n) v := by
      rw [rect_const]; omega
    symm
    refine rect_tight ?_ eq i (by omega) j hj
    intro r hr c hcc
    simpa only [dz r (by omega) c hcc, dz (r+1) (by omega) c hcc, mul_zero, add_zero] using
      hv r (by omega) c hcc
  · intro j hj
    have low : ∀ k ∈ range n, 515 ≤ t k := by
      intro k hk
      rw [mem_range] at hk
      simpa only [dz 0 hm (2*k) (by omega), dz 0 hm (2*k+1) (by omega), mul_zero, add_zero]
        using ht k hk
    have eq : (∑ _ ∈ range n, 515) = ∑ k ∈ range n, t k := by
      rw [sum_const, card_range, smul_eq_mul]; omega
    exact ((sum_eq_sum_iff_of_le (f := fun _ => 515) low).mp eq j (mem_range.mpr hj)).symm

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
