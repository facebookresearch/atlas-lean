/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Alternation
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Wires between cells in alternating row order

Horizontal wires use consecutive blocks. Vertical wires have a common sum of
endpoint block numbers across a row boundary. Those going from odd rows use
positions six and seven and acquire a half-open interval of blocks in addition
to the open interval between vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free.Drawing

@[expose] public section

/-- The comparison bit in the order of vertex positions. -/
def before (x y : ℕ) : ZMod 2 := if x < y then 1 else 0

/-- One of two horizontal wires between successive blocks. -/
def Horizontal (a b : ℕ) : Prop :=
  b / 311 = a / 311 + 1 ∧ 4 ≤ a % 311 ∧ a % 311 ≤ 5 ∧ a % 311 + b % 311 = 5

/-- A vertical wire starting on a row of parity `neg`, in a layout of width `n`.
Reversing column order makes the two endpoint blocks symmetric about the row break. -/
def Vertical (n : ℕ) (neg : Bool) (a b : ℕ) : Prop :=
  ∃ i : ℕ, decide (i % 2 = 1) = neg ∧ i * n ≤ a / 311 ∧ a / 311 < i * n + n ∧
    a / 311 + b / 311 + 1 = 2 * (i * n + n) ∧
    (if neg then 6 ≤ a % 311 ∧ a % 311 ≤ 7 ∧ a % 311 + b % 311 = 13
     else 2 ≤ a % 311 ∧ a % 311 ≤ 3 ∧ a % 311 + b % 311 = 5)

/-- A seam is either a horizontal wire with `neg = false` or a vertical wire of width `n`
whose starting row is odd exactly when `neg = true`. -/
def Seam (n : ℕ) (neg : Bool) (a b : ℕ) : Prop :=
  (neg = false ∧ Horizontal a b) ∨ Vertical n neg a b

/-- The endpoint potential of a seam, with a correction on odd row boundaries. -/
def wire (neg : Bool) (a b x : ℕ) : ZMod 2 :=
  (if a < x ∧ x < b then 1 else 0) +
    (if neg ∧ a / 311 < x / 311 ∧ x / 311 ≤ b / 311 then 1 else 0)

end

variable {n a b c d : ℕ} {neg : Bool}

/-- For distinct positions `a` and `b`, the two comparison bits in opposite orders sum to
one modulo two. -/
public theorem before_add (hne : a ≠ b) : before a b + before b a = 1 := by
  rcases lt_or_gt_of_ne hne with h | h <;> simp [before, h, not_lt.mpr h.le]

/-- Exchanging two endpoint pairs with no endpoint in common preserves the parity of
the four strict comparisons between the pairs. -/
public theorem swap (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    alternation before a b c d = alternation before c d a b := by
  apply CharTwo.add_eq_zero.mp
  have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) (before_add hac) (before_add had))
    (congrArg₂ (· + ·) (before_add hbc) (before_add hbd))
  rw [CharTwo.add_self_eq_zero] at h
  unfold alternation
  exact (by ring : _ = _).trans h

/-- A seam from `a` to `b` satisfies `a < b`, and both positions modulo 311 are below 8. -/
public theorem Seam.bounds (h : Seam n neg a b) :
    a < b ∧ a % 311 < 8 ∧ b % 311 < 8 := by
  rcases h with ⟨_, h⟩ | ⟨i, _, h⟩
  · unfold Horizontal at h
    omega
  · split at h <;> omega

private theorem band {i j : ℕ} (hi : decide (i % 2 = 1) = neg)
    (hj : decide (j % 2 = 1) = neg) (n : ℕ) :
    i * n = j * n ∨ i * n + 2 * n ≤ j * n ∨ j * n + 2 * n ≤ i * n := by
  have h : i = j ∨ i + 2 ≤ j ∨ j + 2 ≤ i := by
    cases neg <;> simp at hi hj <;> omega
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact .inr (.inl (by simpa [Nat.add_mul] using Nat.mul_le_mul_right n h))
  · exact .inr (.inr (by simpa [Nat.add_mul] using Nat.mul_le_mul_right n h))

private theorem nested (h : Seam n neg a b) (k : Seam n neg c d) :
    (a < c ∧ c < b) ↔ (a < d ∧ d < b) := by
  rcases h with ⟨rfl, h⟩ | ⟨i, hi, h⟩ <;>
    rcases k with ⟨e, k⟩ | ⟨j, hj, k⟩
  · unfold Horizontal at h k
    omega
  · unfold Horizontal at h
    simp only [Bool.false_eq_true, ↓reduceIte] at k
    omega
  · rw [e] at h
    unfold Horizontal at k
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    omega
  · have := band hi hj n
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h k <;> omega

private theorem correction (h : Seam n true a b) (k : Seam n true c d) :
    ((a / 311 < c / 311 ∧ c / 311 ≤ b / 311) ↔ (c / 311 < a / 311 ∧ a / 311 ≤ d / 311)) ∧
    ((a / 311 < d / 311 ∧ d / 311 ≤ b / 311) ↔ (c / 311 < b / 311 ∧ b / 311 ≤ d / 311)) ∨
    ((a / 311 < c / 311 ∧ c / 311 ≤ b / 311) ↔ (a / 311 < d / 311 ∧ d / 311 ≤ b / 311)) ∧
    ((c / 311 < a / 311 ∧ a / 311 ≤ d / 311) ↔ (c / 311 < b / 311 ∧ b / 311 ≤ d / 311)) := by
  rcases h with ⟨e, _⟩ | ⟨i, hi, h⟩
  · contradiction
  rcases k with ⟨e, _⟩ | ⟨j, hj, k⟩
  · contradiction
  have := band hi hj n
  omega

private theorem interval (hab : a < b) (hy : b ≠ c) :
    (if a < c ∧ c < b then (1 : ZMod 2) else 0) = before a c + before b c := by
  unfold before
  split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]

/-- For a seam from `a` to `b`, if `c` and `d` lie in the same block of 311 positions and
neither equals `b`, the two wire values at `c` and `d` sum to the alternation of `(a, b)`
and `(c, d)` in position order. -/
public theorem wire_add (h : Seam n neg a b)
    (hc' : b ≠ c) (hd' : b ≠ d) (he : c / 311 = d / 311) :
    wire neg a b c + wire neg a b d = alternation before a b c d := by
  rw [wire, wire, interval h.bounds.1 hc', interval h.bounds.1 hd',
    add_add_add_comm, he, CharTwo.add_self_eq_zero, add_zero, add_add_add_comm]
  rfl

private theorem positive (h : Seam n false a b) (hbc : b ≠ c) (hbd : b ≠ d) :
    wire false a b c + wire false a b d = alternation before a b c d := by
  simp only [wire, Bool.false_eq_true, false_and, ↓reduceIte, add_zero,
    interval h.bounds.1 hbc, interval h.bounds.1 hbd]
  exact add_add_add_comm ..

private theorem opposite (h : Seam n true a b) (k : Seam n false c d) :
    wire true a b c = 0 ∧ wire true a b d = 0 := by
  have hp : c % 311 < 6 ∧ d % 311 < 6 := by
    rcases k with ⟨_, k⟩ | ⟨_, _, k⟩
    · unfold Horizontal at k
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte] at k
      omega
  rcases h with ⟨e, _⟩ | ⟨i, _, h⟩
  · contradiction
  simp only [↓reduceIte] at h
  have eq (x : ℕ) (hx : x % 311 < 6) : wire true a b x = 0 := by
    have hh : (a < x ∧ x < b) ↔ (a / 311 < x / 311 ∧ x / 311 ≤ b / 311) := by omega
    simp only [wire, true_and, hh, CharTwo.add_self_eq_zero]
  exact ⟨eq _ hp.1, eq _ hp.2⟩

/-- For seams `(a, b)` and `(c, d)` of the same width `n` with no common endpoint, the sum
of their wire values at the opposite endpoints equals the parity of the four strict
comparisons between the pairs, even when both seams join the same two blocks. -/
public theorem seams_add {s t : Bool} (h : Seam n s a b) (k : Seam n t c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    wire s a b c + wire s a b d + (wire t c d a + wire t c d b) =
      alternation before a b c d := by
  cases s <;> cases t
  · rw [positive h hbc hbd, positive k had.symm hbd.symm, swap hac had hbc hbd,
      CharTwo.add_self_eq_zero]
    rw [← positive k had.symm hbd.symm]
    simp [wire, nested k h, CharTwo.add_self_eq_zero]
  · rw [positive h hbc hbd, (opposite k h).1, (opposite k h).2, zero_add, add_zero]
  · rw [positive k had.symm hbd.symm, (opposite h k).1, (opposite h k).2, zero_add, zero_add,
      swap hac had hbc hbd]
  · have hzero : alternation before a b c d = 0 := by
      unfold alternation
      rw [add_add_add_comm, ← interval h.bounds.1 hbc, ← interval h.bounds.1 hbd]
      simp only [nested h k, CharTwo.add_self_eq_zero]
    rw [hzero]
    simp only [wire, true_and, nested h k, nested k h]
    rw [add_add_add_comm _ _ (if a < d ∧ d < b then 1 else 0), CharTwo.add_self_eq_zero,
      zero_add, add_add_add_comm (if c < b ∧ b < d then 1 else 0), CharTwo.add_self_eq_zero,
      zero_add]
    rcases correction h k with h | h <;> simp only [h.1, h.2, CharTwo.add_self_eq_zero]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free.Drawing
