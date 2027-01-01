/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Emit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ranges for the private blocks and for the shared terminals

The indices of private vertices are translated by two nested prefix sums. Horizontal,
top-pair and vertical bundles occupy three consecutive rectangles below these indices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Emit

open Finset

@[expose] public section

/-- A terminal address consists of its class, row, column and lane. -/
def addr (r c : ℕ) (a : Port) : ℕ × ℕ × ℕ × Fin 4 :=
  if a.1 = 0 then if r = 0 then (0, 0, c / 2, a.2) else (1, r, c, a.2)
  else if a.1 = 1 then (2, r, c, a.2)
  else if a.1 = 2 then (1, r + 1, c, a.2)
  else (2, r, c + 1, a.2)

private theorem interval {f : ℕ → ℕ} {k n i : ℕ} (hk : k < n) (hi : i < f k) :
    (∑ j ∈ range k, f j) + i < ∑ j ∈ range n, f j := by
  refine lt_of_lt_of_le (Nat.add_lt_add_left hi _) ?_
  rw [← sum_range_succ]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => Nat.zero_le _)

private theorem findBlock {f : ℕ → ℕ} {i n : ℕ} (hi : i < ∑ j ∈ range n, f j) :
    ∃ k < n, ∃ u < f k, (∑ j ∈ range k, f j) + u = i := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    rw [sum_range_succ] at hi
    by_cases h : i < ∑ j ∈ range n, f j
    · obtain ⟨k, hk, u, hu, he⟩ := ih h
      exact ⟨k, by omega, u, hu, he⟩
    exact ⟨n, by omega, i - ∑ j ∈ range n, f j, by omega, by omega⟩

private theorem interval_unique {f : ℕ → ℕ} {k l i j : ℕ} (hi : i < f k) (hj : j < f l)
    (h : (∑ r ∈ range k, f r) + i = (∑ r ∈ range l, f r) + j) : k = l ∧ i = j := by
  rcases lt_trichotomy k l with hl | rfl | hl
  · have := interval hl hi; omega
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · have := interval hl hj; omega

private theorem rect {n m r c : ℕ} (hr : r < m) (hc : c < n) : r * n + c < m * n := by
  have h := Nat.mul_le_mul_right n (show r + 1 ≤ m from hr)
  rw [Nat.succ_mul] at h
  omega

private def decodeBundle (m n b : ℕ) : ℕ × ℕ × ℕ :=
  if b < horizontals m n then (2, b / (2 * n + 1), b % (2 * n + 1))
  else if b < horizontals m n + n then (0, 0, b - horizontals m n)
  else (1, (b - (horizontals m n + n)) / (2 * n) + 1, (b - (horizontals m n + n)) % (2 * n))

private def encodeBundle (m n : ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  if x.1 = 0 then horizontals m n + x.2.2
  else if x.1 = 1 then horizontals m n + n + ((x.2.1 - 1) * (2 * n) + x.2.2)
  else x.2.1 * (2 * n + 1) + x.2.2

private theorem rect_div {n c : ℕ} (r : ℕ) (hc : c < n) :
    (r * n + c) / n = r ∧ (r * n + c) % n = c := by
  rw [Nat.mul_comm r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hc, Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem decoded {m n r c : ℕ} (hr : r < m) (hc : c < 2 * n) (s k : Fin 4) :
    let q := bundle m n r c s
    let d := decodeBundle m n q
    q < horizontals m n + n + m * (2 * n) ∧
      (d.1, d.2.1, d.2.2, k) = addr r c (s, k) ∧ encodeBundle m n d = q := by
  have hh (j : ℕ) (hj : j < 2 * n + 1) :
      decodeBundle m n (r * (2 * n + 1) + j) = (2, r, j) ∧
        r * (2 * n + 1) + j < horizontals m n := by
    have h : r * (2 * n + 1) + j < horizontals m n := rect hr hj
    simp only [decodeBundle, h, ↓reduceIte, (rect_div r hj).1, (rect_div r hj).2, and_self]
  have hv (i : ℕ) (hi : i < m) :
      decodeBundle m n (horizontals m n + n + (i * (2 * n) + c)) = (1, i + 1, c) ∧
        i * (2 * n) + c < m * (2 * n) := by
    refine ⟨?_, rect hi hc⟩
    unfold decodeBundle
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      (rect_div i hc).1, (rect_div i hc).2]
  rcases (show ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 by decide) s with
    rfl | rfl | rfl | rfl
  · by_cases h : r = 0
    · have hu : decodeBundle m n (horizontals m n + c / 2) = (0, 0, c / 2) := by
        unfold decodeBundle
        rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      norm_num [bundle, addr, h, hu, encodeBundle]; omega
    · obtain ⟨hu, he⟩ := hv (r - 1) (by omega)
      norm_num [bundle, addr, h, hu, encodeBundle, Nat.sub_add_cancel (show 1 ≤ r by omega)]
      omega
  · obtain ⟨hu, he⟩ := hh c (by omega)
    norm_num [bundle, addr, hu, encodeBundle]; omega
  · obtain ⟨hu, he⟩ := hv r hr
    norm_num [bundle, addr, hu, encodeBundle]; omega
  · obtain ⟨hu, he⟩ := hh (c + 1) (by omega)
    norm_num [bundle, addr, hu, encodeBundle]; omega

variable (T : Table) {m n : ℕ} (bits : Word)

/-- Terminal labels lie below the first private block. -/
theorem port_lt {r c : ℕ} (hr : r < m) (hc : c < 2 * n) (a : Port) :
    number T m n bits r c (.inr a) < shared m n := by
  have h := (decoded hr hc a.1 a.2).1
  rcases a with ⟨s, k⟩
  simp only [number, shared] at *
  omega

/-- The indexing of the terminals identifies exactly the matching addresses. -/
theorem port_eq {r c i j : ℕ} (hr : r < m) (hc : c < 2 * n) (hi : i < m) (hj : j < 2 * n)
    (a b : Port) : number T m n bits r c (.inr a) = number T m n bits i j (.inr b) ↔
      addr r c a = addr i j b := by
  rcases a with ⟨s, k⟩
  rcases b with ⟨u, l⟩
  obtain ⟨_, ha, ea⟩ := decoded hr hc s k
  obtain ⟨_, hb, eb⟩ := decoded hi hj u l
  rw [← ha, ← hb, number, number]
  constructor
  · intro h
    rw [show bundle m n r c s = bundle m n i j u by omega, show k = l by omega]
  · simp only [Prod.mk.injEq]
    rintro ⟨h₁, h₂, h₃, rfl⟩
    have he := Prod.ext h₁ (Prod.ext h₂ h₃)
    rw [show bundle m n r c s = bundle m n i j u from
      ea.symm.trans ((congrArg (encodeBundle m n) he).trans eb)]

/-- In a cell of the `m` by `2 * n` grid, a private vertex with valid local index receives
a number between the shared range and the end of the board. -/
theorem inner_bounds {r c k : ℕ} (hr : r < m) (hc : c < 2 * n)
    (hk : k < (tile T m n bits r c).1) :
    shared m n ≤ number T m n bits r c (.inl k) ∧
      number T m n bits r c (.inl k) < (board T m n bits).1 := by
  have h : colPrefix T m n bits r c + k < colPrefix T m n bits r (2 * n) :=
    interval (f := fun j => (tile T m n bits r j).1) hc hk
  have he : rowPrefix T m n bits r + (colPrefix T m n bits r c + k) < rowPrefix T m n bits m :=
    interval (f := fun i => colPrefix T m n bits i (2 * n)) hr h
  simp only [number, board]
  omega

/-- Private numbers identify the row, column and local vertex. -/
theorem inner_eq {r c i j k l : ℕ} (hc : c < 2 * n) (hj : j < 2 * n)
    (hk : k < (tile T m n bits r c).1) (hl : l < (tile T m n bits i j).1)
    (he : number T m n bits r c (.inl k) = number T m n bits i j (.inl l)) :
    r = i ∧ c = j ∧ k = l := by
  have h (a b u : ℕ) (hb : b < 2 * n) (hu : u < (tile T m n bits a b).1) :
      colPrefix T m n bits a b + u < colPrefix T m n bits a (2 * n) :=
    interval (f := fun j => (tile T m n bits a j).1) hb hu
  simp only [number, Nat.add_assoc, Nat.add_right_inj] at he
  obtain ⟨rfl, h'⟩ := interval_unique (f := fun a => colPrefix T m n bits a (2 * n))
    (h r c k hc hk) (h i j l hj hl) he
  exact ⟨rfl, interval_unique (f := fun j => (tile T m n bits r j).1) hk hl h'⟩

/-- For positive `m` and `n`, every number below `shared m n` labels a grid terminal. -/
theorem terminal_cover (hm : 0 < m) (hn : 0 < n) {x : ℕ} (hx : x < shared m n) :
    ∃ r < m, ∃ c < 2 * n, ∃ a : Port, number T m n bits r c (.inr a) = x := by
  let b := x / 4
  let k : Fin 4 := ⟨x % 4, Nat.mod_lt _ (by decide)⟩
  have h : b < horizontals m n + n + m * (2 * n) := by unfold shared at hx; dsimp [b]; omega
  have go (r c : ℕ) (hr : r < m) (hc : c < 2 * n) (s : Fin 4) (he : bundle m n r c s = b) :
      ∃ r < m, ∃ c < 2 * n, ∃ a : Port, number T m n bits r c (.inr a) = x := by
    exact ⟨r, hr, c, hc, (s, k), by rw [number, he]; exact Nat.div_add_mod _ _⟩
  by_cases hh : b < horizontals m n
  · let w := 2 * n + 1
    have hr : b / w < m := (Nat.div_lt_iff_lt_mul (by dsimp [w]; omega)).mpr hh
    have hc := Nat.mod_lt b (by dsimp [w]; omega : 0 < w)
    have he : b / w * w + b % w = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    by_cases he' : b % w < 2 * n
    · exact go _ _ hr he' 1 he
    · apply go _ (2 * n - 1) hr (by omega) 3
      change b / w * w + (2 * n - 1 + 1) = b
      rw [show 2 * n - 1 + 1 = b % w by dsimp [w] at *; omega, he]
  by_cases ht : b < horizontals m n + n
  · apply go 0 (2 * (b - horizontals m n)) hm (by omega) 0
    norm_num [bundle]; omega
  let q := b - (horizontals m n + n)
  have hq : q < m * (2 * n) := by dsimp [q]; omega
  apply go _ _ ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n)).mpr hq)
    (Nat.mod_lt q (by omega)) 2
  change horizontals m n + n + (q / (2 * n) * (2 * n) + q % (2 * n)) = b
  rw [Nat.mul_comm (q / (2 * n)), Nat.div_add_mod, Nat.add_sub_of_le (le_of_not_gt ht)]

/-- The prefix sums leave no holes in the private part of the numbering. -/
theorem inner_cover {x : ℕ} (hx : shared m n ≤ x) (hb : x < (board T m n bits).1) :
    ∃ r < m, ∃ c < 2 * n, ∃ k < (tile T m n bits r c).1, number T m n bits r c (.inl k) = x := by
  have h : x - shared m n < rowPrefix T m n bits m := by simp only [board] at hb; omega
  obtain ⟨r, hr, j, hj, er⟩ := findBlock (f := fun i => colPrefix T m n bits i (2 * n)) h
  obtain ⟨c, hc, k, hk, ec⟩ := findBlock (f := fun i => (tile T m n bits r i).1) hj
  refine ⟨r, hr, c, hc, k, hk, ?_⟩
  change rowPrefix T m n bits r + j = _ at er
  change colPrefix T m n bits r c + k = _ at ec
  rw [number]; omega

end

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Emit
