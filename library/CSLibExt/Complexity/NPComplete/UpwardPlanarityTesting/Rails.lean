/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.IntervalCases

/-!
# Encoding clauses by balanced grid flows

A pair of horizontal rails carries a sign and its opposite. A vertical unit wire crosses
weight-two rails without changing either flow. At the selected rail it shifts left one
position, sharing a unit edge with the rail. This forces the sign on the wire. Groups of
four wires meet at each end, so their signs sum to zero. Two such equations encode a
clause relative to a common reference sign.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

open MetaMathlibExt.ComplexityTheory MonotoneThreeSat
open MetaMathlibExt.BitstringEncoding Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding

private abbrev Field := ℕ → ℕ → ℤ
private abbrev Weight := ℕ → ℕ → ℕ
private abbrev Link := ℕ × ℕ × Bool × ℕ

-- The coordinates of a horizontal (vertical) edge are those of its right (upper) end.
private def Conserves (h v : Field) : Prop :=
  ∀ x y, h (x + 1) y + v x (y + 1) = h x y + v x y

private def Realizes (a b : Weight) : Prop :=
  ∃ h v : Field, (∀ x y, (h x y).natAbs = a x y) ∧
    (∀ x y, (v x y).natAbs = b x y) ∧ Conserves h v

private def emit (x y : ℕ) (b : Bool) (w : ℕ) : List Link :=
  if w = 0 then [] else [(x, y, b, w)]

private def board (n : ℕ) (a b : Weight) : Grid :=
  (List.replicate (n + 9) false, (List.range n).flatMap fun x =>
    (List.range n).flatMap fun y =>
      emit (x + 3) (y + 4) false (a x y) ++ emit (x + 4) (y + 3) true (b x y))

private def Small (n : ℕ) (a : Weight) : Prop :=
  ∀ x y, a x y ≠ 0 → x < n ∧ y < n ∧ a x y ≤ 2

private theorem board_mem {n : ℕ} {a b : Weight} (ha : Small n a) (hb : Small n b)
    (u v : ℕ) (d : Bool) (w : ℕ) : (u, v, d, w) ∈ (board n a b).2 ↔
    ∃ x y, w ≠ 0 ∧ u = x + (if d then 4 else 3) ∧ v = y + (if d then 3 else 4) ∧
      w = if d then b x y else a x y := by
  have mem (x y : ℕ) (e : Bool) (z : ℕ) : (u, v, d, w) ∈ emit x y e z ↔
      z ≠ 0 ∧ u = x ∧ v = y ∧ d = e ∧ w = z := by
    by_cases h : z = 0 <;> simp [emit, h]
  simp only [board, List.mem_flatMap, List.mem_range, List.mem_append, mem]
  cases d <;> simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false,
    or_false, false_or, ite_true, ite_false, true_and] <;> constructor
  · rintro ⟨x, -, y, -, h, rfl, rfl, rfl⟩; exact ⟨x, y, h, rfl, rfl, rfl⟩
  · rintro ⟨x, y, h, rfl, rfl, rfl⟩
    exact ⟨x, (ha x y h).1, y, (ha x y h).2.1, h, rfl, rfl, rfl⟩
  · rintro ⟨x, -, y, -, h, rfl, rfl, rfl⟩; exact ⟨x, y, h, rfl, rfl, rfl⟩
  · rintro ⟨x, y, h, rfl, rfl, rfl⟩
    exact ⟨x, (hb x y h).1, y, (hb x y h).2.1, h, rfl, rfl, rfl⟩

private theorem board_valid {n : ℕ} {a b : Weight} (ha : Small n a) (hb : Small n b) :
    Grid.Valid (board n a b) := by
  simp only [Grid.Valid, board_mem ha hb, show (board n a b).1.length = n + 9 by simp [board]]
  refine ⟨by omega, ?_, ?_⟩
  · rintro _ _ d _ ⟨x, y, h, rfl, rfl, rfl⟩
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at *
    · have := ha x y h; omega
    · have := hb x y h; omega
  · rintro _ _ d _ _ ⟨x, y, -, rfl, rfl, rfl⟩ ⟨x', y', -, ex, ey, rfl⟩
    rw [Nat.add_right_cancel ex, Nat.add_right_cancel ey]

private theorem board_iff {n : ℕ} {a b : Weight} (ha : Small n a) (hb : Small n b)
    (hl : ∀ y, a 0 y = 0) (hd : ∀ x, b x 0 = 0) :
    Grid.Balanced (board n a b) ↔ Realizes a b := by
  simp only [Grid.Balanced, board_mem ha hb]
  constructor
  · rintro ⟨f, hf, hs, he⟩
    refine ⟨fun x y => f (x + 3) (y + 4) false, fun x y => f (x + 4) (y + 3) true,
      ?_, ?_, fun x y => he (x + 4) (y + 4)⟩
    · intro x y
      by_cases h : a x y = 0
      · rw [h, Int.natAbs_eq_zero]
        by_contra hn
        obtain ⟨_, i, j, hw, ei, ej, rfl⟩ := hs _ _ _ hn
        exact hw (by simpa [Nat.add_right_cancel ei, Nat.add_right_cancel ej] using h)
      exact hf _ _ _ _ ⟨x, y, h, rfl, rfl, rfl⟩
    · intro x y
      by_cases h : b x y = 0
      · rw [h, Int.natAbs_eq_zero]
        by_contra hn
        obtain ⟨_, i, j, hw, ei, ej, rfl⟩ := hs _ _ _ hn
        exact hw (by simpa [Nat.add_right_cancel ei, Nat.add_right_cancel ej] using h)
      exact hf _ _ _ _ ⟨x, y, h, rfl, rfl, rfl⟩
  · rintro ⟨h, v, hh, hv, he⟩
    have h0 (y) : h 0 y = 0 := Int.natAbs_eq_zero.mp ((hh 0 y).trans (hl y))
    have v0 (x) : v x 0 = 0 := Int.natAbs_eq_zero.mp ((hv x 0).trans (hd x))
    refine ⟨fun x y d => if d then (if x < 4 then 0 else v (x - 4) (y - 3))
      else (if y < 4 then 0 else h (x - 3) (y - 4)), ?_, ?_, ?_⟩
    · rintro _ _ d _ ⟨x, y, -, rfl, rfl, rfl⟩
      cases d <;> simp [hh, hv]
    · intro x y d hn
      cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hn ⊢
      · split at hn
        · contradiction
        rename_i hy
        have hx : 3 ≤ x := by by_contra! lt; simp [Nat.sub_eq_zero_of_le lt.le, h0] at hn
        exact ⟨_, x - 3, y - 4, by rw [← hh]; simpa using hn, by omega, by omega, rfl⟩
      · split at hn
        · contradiction
        rename_i hx
        have hy : 3 ≤ y := by by_contra! lt; simp [Nat.sub_eq_zero_of_le lt.le, v0] at hn
        exact ⟨_, x - 4, y - 3, by rw [← hv]; simpa using hn, by omega, by omega, rfl⟩
    · intro x y
      by_cases hx : x < 4
      · simp [hx, Nat.sub_eq_zero_of_le (show x ≤ 3 by omega),
          Nat.sub_eq_zero_of_le (show x - 1 ≤ 3 by omega), h0]
      by_cases hy : y < 4
      · simp [hy, Nat.sub_eq_zero_of_le (show y ≤ 3 by omega),
          Nat.sub_eq_zero_of_le (show y - 1 ≤ 3 by omega), v0]
      obtain ⟨i, rfl⟩ : ∃ i, x = i + 4 := ⟨x - 4, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, y = j + 4 := ⟨y - 4, by omega⟩
      exact he i j

/-! ### Rails and wire positions -/

-- There are `n` pairs of rails, `m` groups of four wires, and `p i` selects the rail for
-- wire `i`. The two end columns close the rail pairs. The two outer rows on each side
-- connect the fourth wire to the middle of the other three.
private def east (m n : ℕ) (p : ℕ → ℕ) (x y : ℕ) : ℕ :=
  let k := x - 1
  let t := k % 8
  if x = 0 ∨ 8 * m + 1 < x then 0
  else if y = 0 then (if 3 < t ∧ t < 8 then 1 else 0)
  else if y = 1 then (if 1 < t ∧ t < 6 then 1 else 0)
  else if y < 2 * n + 2 then (if k % 2 = 1 ∧ p (k / 2) = y - 2 then 1 else 2)
  else if y = 2 * n + 2 then (if 0 < t ∧ t < 5 then 1 else 0)
  else if y = 2 * n + 3 then (if 2 < t ∧ t < 7 then 1 else 0)
  else 0

private def north (m n : ℕ) (p : ℕ → ℕ) (x y : ℕ) : ℕ :=
  let k := x - 1
  if x = 0 ∨ x = 8 * m + 1 then (if 2 < y ∧ y < 2 * n + 2 ∧ y % 2 = 1 then 2 else 0)
  else if 8 * m + 1 < x then 0
  else if y = 1 then (if k % 4 = 3 then 1 else 0)
  else if y = 2 * n + 3 then (if k % 4 = 2 then 1 else 0)
  else if 1 < y ∧ y < 2 * n + 3 then
    if p (k / 2) < y - 2 then (if k % 2 = 0 then 1 else 0) else k % 2
  else 0

private def rails (m n : ℕ) (p : ℕ → ℕ) : Grid :=
  board (8 * m + 2 * n + 5) (east m n p) (north m n p)

private theorem sizes (m n : ℕ) (p : ℕ → ℕ) :
    Small (8 * m + 2 * n + 5) (east m n p) ∧ Small (8 * m + 2 * n + 5) (north m n p) := by
  constructor <;> intro x y
  · unfold east; dsimp only; split_ifs <;> omega
  · unfold north; dsimp only; split_ifs <;> omega

private theorem rails_iff (m n : ℕ) (p : ℕ → ℕ) :
    Grid.Balanced (rails m n p) ↔ Realizes (east m n p) (north m n p) :=
  board_iff (sizes m n p).1 (sizes m n p).2 (by simp [east]) (by simp [north])

private def Signs (s : ℕ → ℤ) : Prop :=
  (∀ j, (s j).natAbs = 1) ∧ ∀ i, s (2 * i + 1) = -s (2 * i)

private def Sums (m : ℕ) (p : ℕ → ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ i < m, s (p (4 * i)) + s (p (4 * i + 1)) + s (p (4 * i + 2)) + s (p (4 * i + 3)) = 0

-- At a cut just before rail `j`, the wire is on the right up to and including the
-- selected rail, and on the left thereafter.
private theorem pair_weights {m n i j : ℕ} (p : ℕ → ℕ) (hi : i < 4 * m) (hj : j < 2 * n) :
    east m n p (2 * i + 1) (j + 2) = 2 ∧
    east m n p (2 * i + 2) (j + 2) = (if p i = j then 1 else 2) ∧
    east m n p (2 * i + 3) (j + 2) = 2 := by
  simp [east, show (2 * i + 1) / 2 = i by omega, show 2 * i + 1 - 1 = 2 * i by omega,
    show 2 * i + 2 - 1 = 2 * i + 1 by omega, show 2 * i + 3 - 1 = 2 * i + 2 by omega,
    show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 2) % 2 = 0 by omega,
    show ¬8 * m + 1 < 2 * i + 1 by omega, show ¬8 * m + 1 < 2 * i + 2 by omega,
    show ¬8 * m + 1 < 2 * i + 3 by omega, hj]

private theorem wire_weights {m n i j : ℕ} (p : ℕ → ℕ) (hi : i < 4 * m) (hj : j ≤ 2 * n) :
    north m n p (2 * i + 1) (j + 2) = (if p i < j then 1 else 0) ∧
    north m n p (2 * i + 2) (j + 2) = (if p i < j then 0 else 1) := by
  simp [north, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega,
    show 2 * i ≠ 8 * m by omega, show 2 * i + 2 ≠ 8 * m + 1 by omega,
    show ¬8 * m + 1 < 2 * i + 1 by omega, show ¬8 * m + 1 < 2 * i + 2 by omega,
    show j ≠ 2 * n + 1 by omega, show j + 2 < 2 * n + 3 by omega]

/-! ### Reading signs from a circulation -/

section Recover

variable {m n : ℕ} {p : ℕ → ℕ} {h v : Field}
  (hh : ∀ x y, (h x y).natAbs = east m n p x y)
  (hv : ∀ x y, (v x y).natAbs = north m n p x y) (he : Conserves h v)

include hh hv he

-- At an ordinary crossing the two magnitudes are different. At the bend two unit
-- currents sum to a double current, so both must agree with it.
private theorem across {i j : ℕ} (hi : i < 4 * m) (hj : j < 2 * n) :
    h (2 * i + 3) (j + 2) = h (2 * i + 1) (j + 2) ∧
    (p i = j → 2 * v (2 * i + 1) (j + 3) = h (2 * i + 1) (j + 2)) ∧
    (p i < j → v (2 * i + 1) (j + 3) = v (2 * i + 1) (j + 2)) := by
  obtain ⟨a, b, c⟩ := pair_weights p hi hj
  obtain ⟨d, e⟩ := wire_weights p hi hj.le
  obtain ⟨f, g⟩ := wire_weights p hi (show j + 1 ≤ 2 * n by omega)
  rw [← hh] at a b c
  rw [← hv] at d e f g
  have hl := he (2 * i + 1) (j + 2)
  have hr := he (2 * i + 2) (j + 2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hl hr f g
  split_ifs at b d e f g <;> constructor <;> try constructor
  all_goals omega

private theorem along {i j : ℕ} (hi : i ≤ 4 * m) (hj : j < 2 * n) :
    h (2 * i + 1) (j + 2) = h 1 (j + 2) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega,
      (across hh hv he (show i < 4 * m by omega) hj).1, ih (by omega)]

private theorem rise {i : ℕ} (hi : i < 4 * m) {j : ℕ} (hj : j ≤ 2 * n) (hp : p i < j) :
    2 * v (2 * i + 1) (j + 2) = h 1 (p i + 2) := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨-, atTap, pass⟩ := across hh hv he hi (show j < 2 * n by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hp) with h' | h'
    · rw [atTap h', h', along hh hv he hi.le (by omega)]
    · rw [pass h', ih (by omega) h']

private theorem close_left (i : ℕ) :
    h 1 (2 * i + 1 + 2) = -h 1 (2 * i + 2) := by
  have a := hh 0 (2 * i + 2)
  have b := hh 0 (2 * i + 3)
  have c := hv 0 (2 * i + 2)
  have d := hv 0 (2 * i + 4)
  have e1 := he 0 (2 * i + 2)
  have e2 := he 0 (2 * i + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at e1 e2 ⊢
  simp [east, north] at a b c d
  omega

-- Add the conservation laws over the two top rows of one group. Internal edges cancel.
private theorem top_sum (hp : ∀ k < 4 * m, p k < 2 * n) {i : ℕ} (hi : i < m) :
    let y := 2 * n + 2
    v (8 * i + 1) y + v (8 * i + 3) y + v (8 * i + 5) y + v (8 * i + 7) y = 0 := by
  let y := 2 * n + 2
  have seam (k : ℕ) : h (8 * k + 1) y = 0 ∧ h (8 * k + 1) (y + 1) = 0 := by
    rw [← Int.natAbs_eq_zero, ← Int.natAbs_eq_zero (a := h _ (y + 1)), hh, hh]
    simp [east, y]
  have top (x) : v x (y + 2) = 0 := by
    rw [← Int.natAbs_eq_zero, hv]
    simp [north, y]
  have step (j : ℕ) (hj : j < 4) :
      let x := 8 * i + 2 * j + 1
      h (x + 2) y + h (x + 2) (y + 1) = h x y + h x (y + 1) + v x y := by
    let x := 8 * i + 2 * j + 1
    have z := (wire_weights p (show 4 * i + j < 4 * m by omega) (le_refl (2 * n))).2
    rw [show 2 * (4 * i + j) + 2 = x + 1 by unfold x; omega, ← hv] at z
    have h1 := he x y
    have h2 := he x (y + 1)
    have h3 := he (x + 1) y
    have h4 := he (x + 1) (y + 1)
    have t := top x
    have u := top (x + 1)
    simp only [hp (4 * i + j) (by omega), ite_true, Int.natAbs_eq_zero] at z
    simp only [y, x, Nat.add_assoc, Nat.reduceAdd] at *
    omega
  have a := step 0 (by decide)
  have b := step 1 (by decide)
  have c := step 2 (by decide)
  have d := step 3 (by decide)
  have l := seam i
  have r := seam (i + 1)
  rw [show 8 * (i + 1) + 1 = 8 * i + 9 by omega] at r
  simp only [y, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at a b c d l r ⊢
  omega

end Recover

private theorem read_signs {m n : ℕ} {p : ℕ → ℕ} (hp : ∀ i < 4 * m, p i < 2 * n)
    (hb : Grid.Balanced (rails m n p)) : ∃ s, Signs s ∧ Sums m p s := by
  obtain ⟨h, v, hh, hv, he⟩ := (rails_iff m n p).mp hb
  let s (j : ℕ) : ℤ := if j < 2 * n then h 1 (j + 2) / 2 else if j % 2 = 0 then 1 else -1
  have mag (j : ℕ) (hj : j < 2 * n) : (h 1 (j + 2)).natAbs = 2 := by
    rw [hh]; simp [east, hj]
  have tap (i : ℕ) (hi : i < 4 * m) : v (2 * i + 1) (2 * n + 2) = s (p i) := by
    have := rise hh hv he hi le_rfl (hp _ hi)
    simp only [s, hp _ hi, ite_true]
    omega
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro j
    unfold s
    split
    · have := mag j (by assumption); omega
    split <;> rfl
  · intro i
    by_cases hi : i < n
    · have a := mag (2 * i) (by omega)
      have b := close_left hh hv he i
      simp only [s, show 2 * i + 1 < 2 * n by omega, show 2 * i < 2 * n by omega, ite_true]
      omega
    simp [s, show ¬2 * i + 1 < 2 * n by omega, show ¬2 * i < 2 * n by omega,
      show (2 * i + 1) % 2 = 1 by omega]
  · intro i hi
    have e := top_sum hh hv he hp hi
    rw [← tap _ (by omega), ← tap _ (by omega), ← tap _ (by omega), ← tap _ (by omega)]
    simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul, Nat.add_assoc,
      Nat.reduceAdd] using e

/-! ### Constructing the circulation -/

private def hor (m n : ℕ) (p : ℕ → ℕ) (s : ℕ → ℤ) (x y : ℕ) : ℤ :=
  let k := x - 1
  let i := 4 * (k / 8)
  let t := k % 8
  (east m n p x y : ℤ) *
    (if y = 0 then s (p (i + 3))
    else if y = 1 then (if t < 4 then -s (p i) else s (p (i + 2)))
    else if y < 2 * n + 2 then s (y - 2)
    else if y = 2 * n + 2 then (if t < 3 then s (p i) else -s (p (i + 2)))
    else -s (p (i + 3)))

private def vert (m n : ℕ) (p : ℕ → ℕ) (s : ℕ → ℤ) (x y : ℕ) : ℤ :=
  let k := x - 1
  (north m n p x y : ℤ) *
    (if x = 0 then -s (y - 3)
    else if x = 8 * m + 1 then s (y - 3)
    else if y = 1 ∨ y = 2 * n + 3 then
      if k % 8 < 4 then -s (p (4 * (k / 8) + 3)) else s (p (4 * (k / 8) + 3))
    else s (p (k / 2)))

private def AtCell (h v : Field) (x y : ℕ) : Prop :=
  h (x + 1) y + v x (y + 1) = h x y + v x y

private theorem interior {m n i j : ℕ} (p : ℕ → ℕ) (s : ℕ → ℤ) (hi : i < 4 * m)
    (hj : j < 2 * n) :
    AtCell (hor m n p s) (vert m n p s) (2 * i + 1) (j + 2) ∧
    AtCell (hor m n p s) (vert m n p s) (2 * i + 2) (j + 2) := by
  obtain ⟨a, b, c⟩ := pair_weights p hi hj
  obtain ⟨d, e⟩ := wire_weights p hi hj.le
  obtain ⟨f, g⟩ := wire_weights p hi (show j + 1 ≤ 2 * n by omega)
  simp only [AtCell, hor, vert, show j + 2 + 1 = j + 1 + 2 by omega,
    show 2 * i + 1 + 1 = 2 * i + 2 by omega, show 2 * i + 2 + 1 = 2 * i + 3 by omega,
    a, b, c, d, e, f, g]
  simp [hj, hj.ne, show 2 * i ≠ 8 * m by omega, show 2 * i + 2 ≠ 8 * m + 1 by omega,
    show j ≠ 2 * n + 1 by omega, show (2 * i + 1) / 2 = i by omega]
  grind

private theorem sides {m n j : ℕ} (p : ℕ → ℕ) {s : ℕ → ℤ} (hs : Signs s) (hj : j < 2 * n) :
    AtCell (hor m n p s) (vert m n p s) 0 (j + 2) ∧
    AtCell (hor m n p s) (vert m n p s) (8 * m + 1) (j + 2) := by
  have even : 8 * m % 2 = 0 := by omega
  have odd : j % 2 = 1 → s j = -s (j - 1) := by
    intro h
    have eq := hs.2 (j / 2)
    rwa [show 2 * (j / 2) + 1 = j by omega, show 2 * (j / 2) = j - 1 by omega] at eq
  simp [AtCell, hor, vert, east, north, even, hj, show ¬8 * m + 1 < 1 by omega,
    show 8 * m + 1 < 8 * m + 2 by omega, show j + 2 + 1 < 2 * n + 2 ↔ j + 1 < 2 * n by omega]
  split_ifs <;> simp <;> omega

private theorem caps {m n : ℕ} {p : ℕ → ℕ} {s : ℕ → ℤ}
    (hp : ∀ k < 4 * m, p k < 2 * n) (hs : Sums m p s)
    {i t : ℕ} (hi : i < m) (ht : t < 8) :
    let f := AtCell (hor m n p s) (vert m n p s) (8 * i + t + 1)
    f 0 ∧ f 1 ∧ f (2 * n + 2) ∧ f (2 * n + 3) := by
  have e := hs i hi
  have a : ¬8 * m + 1 < 8 * i + t + 1 + 1 := by omega
  have b : ¬8 * m + 1 < 8 * i + t + 1 := by omega
  have c : 8 * i + t ≠ 8 * m := by omega
  have d : p ((8 * i + t) / 2) < 2 * n := hp _ (by omega)
  have pos : 0 < n := by omega
  have last : (8 * i + t + 1) / 8 = i + (t + 1) / 8 := by omega
  have modZ : (8 * (i : ℤ) + t) % 2 = (t : ℤ) % 2 := by omega
  simp only [AtCell, hor, east, Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    one_ne_zero, and_false, and_self, a, or_self, ↓reduceIte, add_tsub_cancel_right, Nat.cast_ite,
    Nat.cast_one, CharP.cast_eq_zero, ite_mul, one_mul, zero_mul, vert, north,
    Nat.add_right_cancel_iff, c, b, zero_add, Nat.right_eq_add, or_false, Nat.mul_add_mod_self_left,
    mul_ite, mul_neg, zero_ne_one, not_lt_zero, lt_add_iff_pos_left, add_pos_iff, Order.lt_two_iff,
    zero_le, mul_pos_iff_of_pos_left, pos, Nat.ofNat_pos, and_true, add_zero, Nat.reduceAdd,
    OfNat.ofNat_ne_one, Std.le_refl, Order.lt_add_one_iff, tsub_self, Int.natCast_emod,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.reduceEqDiff, lt_self_iff_false,
    show 2 * n + 2 + 1 = 2 * n + 3 by omega, or_true, add_lt_add_iff_left, Nat.lt_add_one, d,
    Nat.not_ofNat_le_one, Nat.succ_ne_self, show 2 * n + 3 + 1 = 2 * n + 4 by omega, Nat.reduceLT]
  simp only [last, modZ, show (8 * i + t) / 8 = i by omega,
    show (8 * i + t) / 2 = 4 * i + t / 2 by omega,
    show (8 * i + t + 1) % 8 = (t + 1) % 8 by omega,
    show (8 * i + t) % 4 = t % 4 by omega, show (8 * i + t) % 2 = t % 2 by omega]
  interval_cases t <;> simp <;> omega

private theorem circulation {m n : ℕ} {p : ℕ → ℕ} {s : ℕ → ℤ}
    (hp : ∀ k < 4 * m, p k < 2 * n) (hs : Signs s) (he : Sums m p s) :
    Conserves (hor m n p s) (vert m n p s) := by
  intro x y
  change AtCell _ _ x y
  by_cases out : 8 * m + 1 < x ∨ 2 * n + 3 < y
  · have a : east m n p x y = 0 := by unfold east; dsimp only; split_ifs <;> omega
    have b : east m n p (x + 1) y = 0 := by unfold east; dsimp only; split_ifs <;> omega
    have c : north m n p x y = 0 := by unfold north; dsimp only; split_ifs <;> omega
    have d : north m n p x (y + 1) = 0 := by unfold north; dsimp only; split_ifs <;> omega
    simp [AtCell, hor, vert, a, b, c, d]
  by_cases mid : 2 ≤ y ∧ y < 2 * n + 2
  · obtain ⟨j, rfl⟩ : ∃ j, y = j + 2 := ⟨y - 2, by omega⟩
    have hj : j < 2 * n := by omega
    have lr := sides (m := m) p hs hj
    by_cases l : x = 0
    · exact l.symm ▸ lr.1
    by_cases r : x = 8 * m + 1
    · exact r.symm ▸ lr.2
    have e := interior p s (show (x - 1) / 2 < 4 * m by omega) hj
    rcases show x = 2 * ((x - 1) / 2) + 1 ∨ x = 2 * ((x - 1) / 2) + 2 by omega with hx | hx
    · rw [hx]; exact e.1
    · rw [hx]; exact e.2
  have rows : y = 0 ∨ y = 1 ∨ y = 2 * n + 2 ∨ y = 2 * n + 3 := by omega
  by_cases side : x = 0 ∨ x = 8 * m + 1
  · rcases side with rfl | rfl <;> rcases rows with rfl | rfl | rfl | rfl <;>
      simp [AtCell, hor, vert, east, north]
  have e := caps hp he (show (x - 1) / 8 < m by omega) (show (x - 1) % 8 < 8 by omega)
  rw [show 8 * ((x - 1) / 8) + (x - 1) % 8 + 1 = x by omega] at e
  rcases rows with rfl | rfl | rfl | rfl
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2

private theorem write_signs {m n : ℕ} {p : ℕ → ℕ} {s : ℕ → ℤ}
    (hp : ∀ k < 4 * m, p k < 2 * n) (hs : Signs s) (he : Sums m p s) :
    Grid.Balanced (rails m n p) := by
  apply (rails_iff m n p).mpr
  refine ⟨hor m n p s, vert m n p s, ?_, ?_, circulation hp hs he⟩
  · intro x y
    unfold hor; dsimp only; rw [Int.natAbs_mul]
    split_ifs <;> simp [hs.1]
  · intro x y
    unfold vert; dsimp only; rw [Int.natAbs_mul]
    split_ifs <;> simp [hs.1]

/-! ### Two zero-sum equations per clause -/

-- Use positions in the list of occurrences rather than the variable numbers, whose
-- binary encodings can be short even when the variable numbers are very large.
private def names (φ : CNF) := φ.flatten.map Prod.fst

private def litRow (φ : CNF) (l : ℕ × Bool) : ℕ :=
  8 * ((names φ).idxOf l.1 + 1) + if l.2 then 0 else 1

private def pin (φ : CNF) (k : ℕ) : ℕ :=
  let j := k / 8
  let c := φ.getD j []
  let t := k % 8
  if t = 0 then litRow φ (c.getD 0 (0, false))
  else if t = 1 then litRow φ (c.getD 1 (0, false))
  else if t = 2 then 8 * j + 2
  else if t = 3 then 8 * j + 4
  else if t = 4 then 8 * j + 3
  else if t = 5 then litRow φ (c.getD 2 (0, false))
  else if t = 6 then 0
  else 8 * j + 6

private def pairs (φ : CNF) := 12 * φ.length + 8

private theorem pin_lt {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i) :
    ∀ k < 4 * (2 * i.2.length), pin i.2 k < 2 * pairs i.2 := by
  have len : ∀ l : CNF, (∀ c ∈ l, c.length = 3) → l.flatten.length = 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro h
      rw [List.flatten_cons, List.length_append, h c (by simp),
        ih (fun d hd => h d (by simp [hd])), List.length_cons]
      omega
  have hl : (names i.2).length = 3 * i.2.length := by
    rw [names, List.length_map]; exact len _ fun c hc => (hw c hc).1
  have bound (a : ℕ × Bool) : litRow i.2 a < 2 * pairs i.2 := by
    have := List.idxOf_le_length (a := a.1) (l := names i.2)
    unfold litRow pairs; split <;> omega
  intro k hk
  unfold pin; dsimp only
  split_ifs <;> first | exact bound _ | unfold pairs; omega

private def clauseEq (φ : CNF) (s : ℕ → ℤ) (j : ℕ) (c : CNFClause) : Prop :=
  let a := s (litRow φ (c.getD 0 (0, false)))
  let b := s (litRow φ (c.getD 1 (0, false)))
  let d := s (litRow φ (c.getD 2 (0, false)))
  a + b + s (8 * j + 2) + s (8 * j + 4) = 0 ∧
  s (8 * j + 3) + d + s 0 + s (8 * j + 6) = 0

private theorem sums_iff (φ : CNF) (s : ℕ → ℤ) : Sums (2 * φ.length) (pin φ) s ↔
    ∀ j < φ.length, clauseEq φ s j (φ.getD j []) := by
  let ok (i : ℕ) := s (pin φ (4 * i)) + s (pin φ (4 * i + 1)) + s (pin φ (4 * i + 2)) +
    s (pin φ (4 * i + 3)) = 0
  have split (j) : clauseEq φ s j (φ.getD j []) ↔ ok (2 * j) ∧ ok (2 * j + 1) := by
    have div (k : ℕ) (hk : k < 8) : (8 * j + k) / 8 = j := by omega
    simp [clauseEq, ok, pin, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, div,
      show 8 * j / 8 = j by omega]
  simp_rw [split]
  change (∀ i < 2 * φ.length, ok i) ↔ _
  constructor
  · exact fun h j hj => ⟨h _ (by omega), h _ (by omega)⟩
  · intro h i hi
    have e := h (i / 2) (by omega)
    rcases show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega with eq | eq
    · rw [eq]; exact e.1
    · rw [eq]; exact e.2

private def val (a : ℕ → Bool) (l : ℕ × Bool) : ℤ := if a l.1 = l.2 then 1 else -1

-- With -1 as the reference, the first extra bit is +1 exactly if both of the first
-- two literals are false. The second equation then forces the third literal to be true.
private def pos (φ : CNF) (a : ℕ → Bool) (j r : ℕ) : ℤ :=
  let c := φ.getD j []
  let u := val a (c.getD 0 (0, false))
  let v := val a (c.getD 1 (0, false))
  let w := val a (c.getD 2 (0, false))
  if r = 0 then (if j = 0 then -1 else if a ((names φ).getD (j - 1) 0) then 1 else -1)
  else if r = 1 then (if u = -1 ∧ v = -1 then 1 else -1)
  else if r = 2 then (if u = 1 ∧ v = 1 then -1 else 1)
  else if u = -1 ∧ v = -1 then 1 else -w

private def assignSigns (φ : CNF) (a : ℕ → Bool) (k : ℕ) : ℤ :=
  let z := pos φ a (k / 8) (k % 8 / 2)
  if k % 2 = 0 then z else -z

private theorem assigned (φ : CNF) (a : ℕ → Bool) : Signs (assignSigns φ a) := by
  constructor
  · intro k
    have h (j r : ℕ) : (pos φ a j r).natAbs = 1 := by
      unfold pos; dsimp only; split_ifs <;> first | rfl | simp [val]; split <;> rfl
    unfold assignSigns; dsimp only; split <;> simp [h]
  · intro i
    simp [assignSigns, show (2 * i + 1) % 2 = 1 by omega,
      show (2 * i + 1) / 8 = 2 * i / 8 by omega,
      show (2 * i + 1) % 8 / 2 = 2 * i % 8 / 2 by omega]

private theorem literal_sign {φ : CNF} (a : ℕ → Bool) {c : CNFClause} (hc : c ∈ φ)
    (l : ℕ × Bool) (hl : l ∈ c) : assignSigns φ a (litRow φ l) = val a l := by
  have hm : l.1 ∈ names φ := List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
  let j := (names φ).idxOf l.1
  have get : (names φ)[j]? = some l.1 := List.getElem?_idxOf hm
  change assignSigns φ a (8 * (j + 1) + if l.2 then 0 else 1) = val a l
  have odd : (8 * (j + 1) + 1) / 8 = j + 1 := by omega
  cases h : l.2 <;> cases g : a l.1 <;>
    simp [assignSigns, pos, odd, get, val, h, g, show (8 * (j + 1) + 1) % 2 = 1 by omega,
      show 8 * (j + 1) % 2 = 0 by omega]

private theorem make_sums {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i)
    (hf : MonotoneThreeSatFeasible i) : ∃ s, Signs s ∧ Sums (2 * i.2.length) (pin i.2) s := by
  obtain ⟨l, -, hl⟩ := hf
  let a := fun x => l.getD x false
  refine ⟨assignSigns i.2 a, assigned _ _, (sums_iff _ _).mpr ?_⟩
  intro j hj
  have hc : i.2.getD j [] ∈ i.2 := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  obtain ⟨u, v, w, eq⟩ := List.length_eq_three.mp (hw _ hc).1
  rw [eq] at hc ⊢
  have good : a u.1 = u.2 ∨ a v.1 = v.2 ∨ a w.1 = w.2 := by
    simpa [CNFClause.satisfies_def, a] using hl _ hc
  change assignSigns i.2 a (litRow i.2 u) + assignSigns i.2 a (litRow i.2 v) + _ + _ = 0 ∧
    _ + assignSigns i.2 a (litRow i.2 w) + _ + _ = 0
  rw [literal_sign a hc u (by simp), literal_sign a hc v (by simp), literal_sign a hc w (by simp)]
  rw [List.getD_eq_getElem?_getD] at eq
  simp [assignSigns, pos, eq, show (8 * j + 2) / 8 = j by omega,
    show (8 * j + 3) / 8 = j by omega, show (8 * j + 4) / 8 = j by omega,
    show (8 * j + 6) / 8 = j by omega, show (8 * j + 2) % 2 = 0 by omega,
    show (8 * j + 3) % 2 = 1 by omega, show (8 * j + 4) % 2 = 0 by omega,
    show (8 * j + 6) % 2 = 0 by omega, List.getD_eq_getElem?_getD, val]
  grind

private theorem of_sums {i : MonotoneThreeSatInstance} (hw : MonotoneThreeSat.WellFormed i)
    {s : ℕ → ℤ} (hs : Signs s) (he : Sums (2 * i.2.length) (pin i.2) s) :
    MonotoneThreeSatFeasible i := by
  let index (x : ℕ) := 8 * ((names i.2).idxOf x + 1)
  let a := List.ofFn fun k : Fin i.1 => decide (s (index k.val) ≠ s 0)
  have miss (l : ℕ × Bool) (hl : l.1 < i.1) (hn : a.getD l.1 false ≠ l.2) :
      s (litRow i.2 l) = s 0 := by
    change s (index l.1 + if l.2 then 0 else 1) = s 0
    have opp := hs.2 (4 * ((names i.2).idxOf l.1 + 1))
    simp only [← Nat.mul_assoc, Nat.reduceMul] at opp
    change s (index l.1 + 1) = -s (index l.1) at opp
    have hx := hs.1 (index l.1)
    have hr := hs.1 0
    cases e : l.2 <;> simp [a, hl, e, opp] at hn ⊢ <;> omega
  refine ⟨a, List.length_ofFn, ?_⟩
  intro c hc
  obtain ⟨h3, hb, -⟩ := hw c hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
  have h := (sums_iff i.2 s).mp he j (List.getElem?_eq_some_iff.mp hj).1
  rw [List.getD_eq_getElem?_getD, hj, Option.getD_some] at h
  obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.mp h3
  by_contra hn
  have bad (l : ℕ × Bool) (hl : l ∈ [u, v, w]) :=
    miss l (hb _ hl) (fun e => hn ⟨l, hl, e⟩)
  change s (litRow i.2 u) + s (litRow i.2 v) + _ + _ = 0 ∧
    _ + s (litRow i.2 w) + _ + _ = 0 at h
  rw [bad u (by simp), bad v (by simp), bad w (by simp)] at h
  have opp := hs.2 (4 * j + 1)
  simp only [show 2 * (4 * j + 1) = 8 * j + 2 by omega, Nat.add_assoc, Nat.reduceAdd] at opp
  have hz := hs.1 0
  have hd := hs.1 (8 * j + 4)
  have hx := hs.1 (8 * j + 6)
  omega

private def check (i : MonotoneThreeSatInstance) : Bool :=
  i.2.all fun c => decide (c.length = 3) && (c.all fun l => decide (l.1 < i.1)) &&
    (c.all Prod.snd || c.all fun l => !l.2)

private theorem check_iff (i : MonotoneThreeSatInstance) :
    check i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [check, MonotoneThreeSat.WellFormed, and_assoc]

-- One group whose wires all read the same rail has no circulation.
private def reject : Grid := rails 1 1 (fun _ => 0)

private theorem reject_spec : Grid.Valid reject ∧ ¬Grid.Balanced reject := by
  refine ⟨board_valid (sizes 1 1 _).1 (sizes 1 1 _).2, ?_⟩
  intro h
  obtain ⟨s, hs, he⟩ := read_signs (m := 1) (n := 1) (p := fun _ => 0) (by intros; decide) h
  have e : s 0 + s 0 + s 0 + s 0 = 0 := he 0 (by decide)
  have z := hs.1 0
  omega

private def transform (i : MonotoneThreeSatInstance) : Grid :=
  if check i then rails (2 * i.2.length) (pairs i.2) (pin i.2) else reject

private theorem transform_spec (i : MonotoneThreeSatInstance) :
    Grid.Valid (transform i) ∧ ((MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i) ↔
      Grid.Balanced (transform i)) := by
  unfold transform
  split
  · rename_i h
    have hw := (check_iff i).mp h
    have := sizes (2 * i.2.length) (pairs i.2) (pin i.2)
    refine ⟨board_valid this.1 this.2, ?_, ?_⟩
    · rintro ⟨-, hf⟩
      obtain ⟨_, hs, he⟩ := make_sums hw hf
      exact write_signs (pin_lt hw) hs he
    · intro hb
      obtain ⟨_, hs, he⟩ := read_signs (pin_lt hw) hb
      exact ⟨hw, of_sums hw hs he⟩
  · rename_i h
    simp [reject_spec.1, reject_spec.2, mt (check_iff i).mpr h]

/-! ### Polynomial-time construction on canonical encodings -/

section Encoding

open MetaMathlibExt FrameLoop
open PolyRaw (const natAdd natMul natSub natDiv fst snd pair snd_fst snd_snd)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem eqTest {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem ltTest {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem residue {f : α → ℕ} (hf : PolyRaw f) (n : ℕ) :
    PolyRaw fun a => f a % n :=
  (natSub hf (natMul (const n) (natDiv hf (const n)))).congr fun _ =>
    Nat.mod_eq_sub_mul_div.symm

private theorem headOr : PolyRaw fun q : List β × β => q.1.headD q.2 := by
  refine ⟨_, polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
    (polyFirstFrame.comp polyFirstFrame), ?_⟩
  rintro ⟨_ | ⟨b, l⟩, d⟩
  · simp [PolyRaw.encode_pair, PolyRaw.encode_nil]
  · have ne : delimit (bitEncode b) ≠ [] := by
      intro h
      simpa [length_delimit] using congrArg List.length h
    simp [PolyRaw.encode_pair, PolyRaw.encode_cons, ne]

private theorem lookup {l : α → List β} {k : α → ℕ} (hl : PolyRaw l) (hk : PolyRaw k) (d : β) :
    PolyRaw fun a => (l a).getD (k a) d := by
  have one := (hl.pair hk).comp PolyRaw.dropTakeOne
  exact ((one.pair (const d)).comp headOr).congr fun _ => by
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop]

private theorem selectRows {l : α → List β} {f : α × β → Bool} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw fun a => (l a).filter fun b => f (a, b) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if f (a, b) then [b] else []) hl
    (PolyRaw.ite hf (PolyRaw.singleton snd) PolyRaw.nil)).congr fun a => ?_
  generalize l a = xs
  induction xs with
  | nil => rfl
  | cons b xs ih => cases h : f (a, b) <;> simp [h, ih]

private theorem every {l : α → List β} {f : α × β → Bool} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw fun a => (l a).all fun b => f (a, b) := by
  have bad := selectRows hl (PolyRaw.boolOp (fun b _ => !b) hf (const true))
  exact (eqTest (bad.comp PolyRaw.length) (const 0)).congr fun a => by
    apply Bool.eq_iff_iff.mpr
    simp [List.filter_eq_nil_iff]

-- Read the first matching position, defaulting to the length for an absent variable.
private theorem firstIndex : PolyRaw fun q : List ℕ × ℕ => q.1.idxOf q.2 := by
  have matches' : PolyRaw fun z : (List ℕ × ℕ) × (ℕ × ℕ) => z.2.1 == z.1.2 :=
    (eqTest snd_fst (fst.comp snd)).congr fun _ => Bool.eq_iff_iff.mpr (by simp)
  have kept := selectRows (fst.comp PolyRaw.zipIdx) matches'
  have indices := PolyRaw.listMap (f := fun _ b => b.2) kept snd_snd
  exact ((indices.pair (fst.comp PolyRaw.length)).comp headOr).congr fun ⟨l, x⟩ => by
    simp [List.headD_eq_head?_getD, List.idxOf, List.findIdx_eq_getD_findIdx?,
      List.findIdx?_eq_fst_find?_zipIdx]

private theorem polyCheck : PolyRaw check := by
  have clause : PolyRaw fun z : MonotoneThreeSatInstance × CNFClause => z.2 := snd
  have valid : PolyRaw fun z : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) =>
      decide (z.2.1 < z.1.1.1) := ltTest snd_fst (fst.comp (fst.comp fst))
  have pol : PolyRaw fun z : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => z.2.2 := snd_snd
  have ok := PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (eqTest (clause.comp PolyRaw.length) (const 3)) (every clause valid))
    (PolyRaw.boolOp Bool.or (every clause pol)
      (every clause (PolyRaw.boolOp (fun b _ => !b) pol (const true))))
  exact every snd ok

private theorem polyLit {φ : α → CNF} {l : α → ℕ × Bool} (hφ : PolyRaw φ) (hl : PolyRaw l) :
    PolyRaw fun a => litRow (φ a) (l a) := by
  have hn : PolyRaw fun a => names (φ a) :=
    PolyRaw.listMap (f := fun _ (l : ℕ × Bool) => l.1) (hφ.comp PolyRaw.flatten) snd_fst
  have h := (hn.pair (hl.comp fst)).comp firstIndex
  exact natAdd (natMul (const 8) (natAdd h (const 1)))
    (PolyRaw.ite (hl.comp snd) (const 0) (const 1))

private theorem polyPin {φ : α → CNF} {k : α → ℕ} (hφ : PolyRaw φ) (hk : PolyRaw k) :
    PolyRaw fun a => pin (φ a) (k a) := by
  have j := natDiv hk (const 8)
  have c := lookup hφ j []
  have lit (i : ℕ) := polyLit hφ (lookup c (const i) (0, false))
  have aux (i : ℕ) := natAdd (natMul (const 8) j) (const i)
  have t (i : ℕ) := eqTest (residue hk 8) (const i)
  exact (PolyRaw.ite (t 0) (lit 0) (PolyRaw.ite (t 1) (lit 1)
    (PolyRaw.ite (t 2) (aux 2) (PolyRaw.ite (t 3) (aux 4) (PolyRaw.ite (t 4) (aux 3)
    (PolyRaw.ite (t 5) (lit 2) (PolyRaw.ite (t 6) (const 0) (aux 6)))))))).congr fun a => by
      simp only [pin, decide_eq_true_eq]

private theorem polyPairs {φ : α → CNF} (hφ : PolyRaw φ) : PolyRaw fun a => pairs (φ a) :=
  natAdd (natMul (const 12) (hφ.comp PolyRaw.length)) (const 8)

private theorem polyEast {φ : α → CNF} {x y : α → ℕ} (hφ : PolyRaw φ) (hx : PolyRaw x)
    (hy : PolyRaw y) : PolyRaw fun a =>
      east (2 * (φ a).length) (pairs (φ a)) (pin (φ a)) (x a) (y a) := by
  have m := natMul (const 2) (hφ.comp PolyRaw.length)
  have n := natMul (const 2) (polyPairs hφ)
  have k := natSub hx (const 1)
  have t := residue k 8
  have band (a b : ℕ) := PolyRaw.ite
    (PolyRaw.boolOp Bool.and (ltTest (const a) t) (ltTest t (const b))) (const 1) (const 0)
  have skip := PolyRaw.boolOp Bool.or (eqTest hx (const 0))
    (ltTest (natAdd (natMul (const 8) m) (const 1)) hx)
  have tap := PolyRaw.boolOp Bool.and (eqTest (residue k 2) (const 1))
    (eqTest (polyPin hφ (natDiv k (const 2))) (natSub hy (const 2)))
  exact (PolyRaw.ite skip (const 0)
    (PolyRaw.ite (eqTest hy (const 0)) (band 3 8)
    (PolyRaw.ite (eqTest hy (const 1)) (band 1 6)
    (PolyRaw.ite (ltTest hy (natAdd n (const 2))) (PolyRaw.ite tap (const 1) (const 2))
    (PolyRaw.ite (eqTest hy (natAdd n (const 2))) (band 0 5)
    (PolyRaw.ite (eqTest hy (natAdd n (const 3))) (band 2 7) (const 0))))))).congr fun a => by
      simp only [east, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

private theorem polyNorth {φ : α → CNF} {x y : α → ℕ} (hφ : PolyRaw φ) (hx : PolyRaw x)
    (hy : PolyRaw y) : PolyRaw fun a =>
      north (2 * (φ a).length) (pairs (φ a)) (pin (φ a)) (x a) (y a) := by
  have m := natMul (const 2) (hφ.comp PolyRaw.length)
  have right := natAdd (natMul (const 8) m) (const 1)
  have n := natMul (const 2) (polyPairs hφ)
  have k := natSub hx (const 1)
  have side := PolyRaw.boolOp Bool.or (eqTest hx (const 0)) (eqTest hx right)
  have close := PolyRaw.boolOp Bool.and (ltTest (const 2) hy)
    (PolyRaw.boolOp Bool.and (ltTest hy (natAdd n (const 2))) (eqTest (residue hy 2) (const 1)))
  have slot (t : ℕ) := PolyRaw.ite (eqTest (residue k 4) (const t)) (const 1) (const 0)
  have mid := PolyRaw.boolOp Bool.and (ltTest (const 1) hy) (ltTest hy (natAdd n (const 3)))
  have up := ltTest (polyPin hφ (natDiv k (const 2))) (natSub hy (const 2))
  have wire := PolyRaw.ite up (PolyRaw.ite (eqTest (residue k 2) (const 0)) (const 1) (const 0))
    (residue k 2)
  exact (PolyRaw.ite side (PolyRaw.ite close (const 2) (const 0))
    (PolyRaw.ite (ltTest right hx) (const 0)
    (PolyRaw.ite (eqTest hy (const 1)) (slot 3)
    (PolyRaw.ite (eqTest hy (natAdd n (const 3))) (slot 2)
    (PolyRaw.ite mid wire (const 0)))))).congr fun a => by
      simp only [north, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

private theorem polyEmit {x y w : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) (b : Bool)
    (hw : PolyRaw w) : PolyRaw fun a => emit (x a) (y a) b (w a) := by
  exact (PolyRaw.ite (eqTest hw (const 0)) PolyRaw.nil
    (PolyRaw.singleton (pair hx (pair hy (pair (const b) hw))))).congr fun _ => by
      simp only [emit, decide_eq_true_eq]

private def span (φ : CNF) : ℕ := 8 * (2 * φ.length) + 2 * pairs φ + 5

private theorem polyRange : PolyRaw fun φ : CNF => List.range (span φ) := by
  have l : PolyRaw fun φ : CNF => φ.length := PolyRaw.length
  have size : PolyRaw span := natAdd (natAdd (natMul (const 8) (natMul (const 2) l))
    (natMul (const 2) (polyPairs PolyRaw.id))) (const 5)
  refine size.range (40 * Polynomial.X + 21) fun φ => ?_
  have := PolyRaw.length_le_encode_list φ
  simp [span, pairs]; omega

private theorem polyRails : PolyRaw fun φ : CNF => rails (2 * φ.length) (pairs φ) (pin φ) := by
  have side : PolyRaw fun φ : CNF => List.replicate (span φ + 9) false := by
    have h := PolyRaw.listMap (f := fun _ _ => false) polyRange (const false)
    exact (h.append (const (List.replicate 9 false))).congr fun φ => by
      simp [List.map_const', List.replicate_add]
  let cell (φ : CNF) (x y : ℕ) :=
    emit (x + 3) (y + 4) false (east (2 * φ.length) (pairs φ) (pin φ) x y) ++
    emit (x + 4) (y + 3) true (north (2 * φ.length) (pairs φ) (pin φ) x y)
  have φ : PolyRaw fun z : (CNF × ℕ) × ℕ => z.1.1 := fst.comp fst
  have x : PolyRaw fun z : (CNF × ℕ) × ℕ => z.1.2 := fst.comp snd
  have y : PolyRaw fun z : (CNF × ℕ) × ℕ => z.2 := snd
  have one : PolyRaw fun z : (CNF × ℕ) × ℕ => cell z.1.1 z.1.2 z.2 :=
    PolyRaw.append (polyEmit (natAdd x (const 3)) (natAdd y (const 4)) false (polyEast φ x y))
      (polyEmit (natAdd x (const 4)) (natAdd y (const 3)) true (polyNorth φ x y))
  exact side.pair (PolyRaw.listFlatMap
    (f := fun l k => (List.range (span l)).flatMap (cell l k)) polyRange
    (PolyRaw.listFlatMap (f := fun z : CNF × ℕ => cell z.1 z.2) (fst.comp polyRange) one))

private theorem polyTransform : PolyRaw transform :=
  PolyRaw.ite polyCheck (snd.comp polyRails) (const reject)

end Encoding

/-- A polynomial map sends all bitstrings to valid grids balanced exactly on monotone 3-SAT. -/
public theorem exists_grid_reduction :
    ∃ w : List Bool → Grid, IsPolyTime w ∧ ∀ x, Grid.Valid (w x) ∧
      (monotoneThreeSatDec x = true ↔ Grid.Balanced (w x)) := by
  open FrameLoop in
    refine ⟨_, PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
        (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))) polyTransform reject, ?_⟩
  intro x
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [monotoneThreeSatDec, hx, reject_spec.1, reject_spec.2]
  | some i => simpa [monotoneThreeSatDec, hx] using transform_spec i

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting
