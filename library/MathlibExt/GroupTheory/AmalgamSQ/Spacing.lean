/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Init
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Periodic spacing of exceptional turns

Each of the two sequences has 64 distinct spacings per period, measured
in multiples of the same positive integer. A single spacing determines both
the sequence and the index modulo 64. Consecutive spacings distinguish the
two directions of traversal.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

/-- Solve a recurrence by bijections in both directions, using `Int.inductionOn'`. -/
theorem exists_steps {X : Type*} (s : ℤ → X ≃ X) (x : X) :
    ∃ f : ℤ → X, f 0 = x ∧ ∀ i, f (i + 1) = s i (f i) := by
  let f (i : ℤ) := Int.inductionOn' (motive := fun _ => X) i 0 x
    (fun k _ y => s k y) (fun k _ y => (s (k - 1)).symm y)
  refine ⟨f, Int.inductionOn'_self, fun i => ?_⟩
  by_cases h : 0 ≤ i
  · exact Int.inductionOn'_add_one h
  · have he : f (i + 1 - 1) = (s (i + 1 - 1)).symm (f (i + 1)) :=
      Int.inductionOn'_sub_one (by omega)
    rw [add_sub_cancel_right] at he
    rw [he, Equiv.apply_symm_apply]

/-- Number of copies of the base period between consecutive exceptional turns.
The two sequences use disjoint ranges of counts. -/
def copies (e : Bool) (i : ℤ) : ℤ := 1024 + (if e then 64 else 0) + i % 64

theorem copies_bounds (e : Bool) (i : ℤ) : 1024 ≤ copies e i ∧ copies e i ≤ 1152 := by
  unfold copies
  split <;> omega

theorem copies_period (e : Bool) (i : ℤ) : copies e (i + 64) = copies e i := by
  unfold copies
  omega

theorem copies_eq {e f : Bool} {i j : ℤ} (h : copies e i = copies f j) :
    e = f ∧ i % 64 = j % 64 := by
  cases e <;> cases f <;> simp [copies] at * <;> omega

/-- Starting indices of consecutive runs. A run starting at `start i` ends just
before `start (i + 1)`. -/
structure Spacing (L : ℤ) (e : Bool) where
  /-- Positive base period. -/
  pos : 0 < L
  /-- Starting indices, extended in both directions. -/
  start : ℤ → ℤ
  /-- The zeroth run starts at the origin. -/
  zero : start 0 = 0
  /-- The prescribed spacings. -/
  step : ∀ i, start (i + 1) = start i + copies e i * L

namespace Spacing

variable {L : ℤ} {e f : Bool} (s : Spacing L e)

/-- The prescribed progression exists at every positive scale. -/
theorem exists_of_pos (h : 0 < L) (e : Bool) : Nonempty (Spacing L e) := by
  obtain ⟨u, hu, hs⟩ := exists_steps (fun i => Equiv.addRight (copies e i * L)) 0
  exact ⟨h, u, hu, hs⟩

theorem bounds (i : ℤ) :
    s.start i + 1024 * L ≤ s.start (i + 1) ∧ s.start (i + 1) ≤ s.start i + 1152 * L := by
  obtain ⟨a, b⟩ := copies_bounds e i
  have := Int.mul_le_mul_of_nonneg_right a s.pos.le
  have := Int.mul_le_mul_of_nonneg_right b s.pos.le
  rw [s.step]
  omega

/-- The starts increase strictly by `strictMono_int_of_lt_succ`, since each run
has positive length. -/
theorem strict : StrictMono s.start := by
  apply strictMono_int_of_lt_succ
  intro i
  have := s.bounds i
  have := s.pos
  omega

theorem locate (k : ℤ) : ∃ i, s.start i ≤ k ∧ k < s.start (i + 1) := by
  induction k using Int.inductionOn' (b := s.start 0) with
  | zero => exact ⟨0, le_rfl, s.strict (by decide)⟩
  | succ k _ ih =>
    obtain ⟨i, hi, hi'⟩ := ih
    by_cases h : k + 1 < s.start (i + 1)
    · exact ⟨i, by omega, h⟩
    · have := s.strict (show i + 1 < i + 1 + 1 by omega)
      exact ⟨i + 1, by omega, by omega⟩
  | pred k _ ih =>
    obtain ⟨i, hi, hi'⟩ := ih
    by_cases h : s.start i ≤ k - 1
    · exact ⟨i, h, by omega⟩
    · have := s.strict (show i - 1 < i by omega)
      exact ⟨i - 1, by omega, by rw [sub_add_cancel]; omega⟩

theorem unique {i j k : ℤ} (hi : s.start i ≤ k) (hi' : k < s.start (i + 1))
    (hj : s.start j ≤ k) (hj' : k < s.start (j + 1)) : i = j := by
  have := s.strict.lt_iff_lt.mp (hi.trans_lt hj')
  have := s.strict.lt_iff_lt.mp (hj.trans_lt hi')
  omega

theorem period (i : ℤ) : s.start (i + 64) = s.start i + s.start 64 := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp [s.zero]
  | succ i _ ih =>
    rw [show i + 1 + 64 = i + 64 + 1 by omega, s.step, copies_period, ih, s.step]
    omega
  | pred i _ ih =>
    have h := s.step (i - 1 + 64)
    rw [copies_period, show i - 1 + 64 + 1 = i + 64 by omega, ih] at h
    have := s.step (i - 1)
    rw [sub_add_cancel] at this
    omega

theorem shift (i n : ℤ) : s.start (i + n * 64) = s.start i + n * s.start 64 := by
  induction n using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ n _ ih =>
    rw [add_mul, one_mul, ← add_assoc, s.period, ih, add_mul, one_mul, add_assoc]
  | pred n _ ih =>
    have := s.period (i + (n - 1) * 64)
    rw [show i + (n - 1) * 64 + 64 = i + n * 64 by omega, ih] at this
    rw [sub_mul, sub_mul, one_mul, one_mul]
    rw [sub_mul, one_mul] at this
    omega

theorem period_lower : 65536 * L ≤ s.start 64 := by
  have aux (n : ℕ) : (n : ℤ) * (1024 * L) ≤ s.start n := by
    induction n with
    | zero => simp [s.zero]
    | succ n ih =>
      have := s.bounds n
      rw [Int.natCast_succ, add_mul, one_mul]
      omega
  have := aux 64
  change 64 * (1024 * L) ≤ s.start 64 at this
  omega

theorem identify (t : Spacing L f) {i j : ℤ}
    (h : s.start (i + 1) - s.start i = t.start (j + 1) - t.start j) :
    e = f ∧ i % 64 = j % 64 := by
  rw [s.step, t.step, add_sub_cancel_left, add_sub_cancel_left] at h
  exact copies_eq (mul_right_cancel₀ s.pos.ne' h)

end Spacing
end MathlibExt.GroupTheory.AmalgamSQ
