/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Certificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Checking integer coefficient lists by evaluation at a large base

Each key denotes a power of the base. If two lists evaluate to the same
integer and the combined absolute coefficient sum is less than the base,
the constant coefficients agree by divisibility. Divide out the base and
repeat. Thus even before like terms have been collected the check implies
equality at every assignment of real values to the keys.
-/

@[expose] public section

namespace MathlibExt.NielsenLengths.Packing

/-- Integer evaluation in base `2 ^ 96`, using shifts for the powers. -/
def code (t : List (ℤ × ℕ)) : ℤ :=
  (t.map fun a => a.1 * (↑((1 : ℕ) <<< (96 * a.2)) : ℤ)).sum

/-- Absolute coefficient sum, with repeated keys counted separately. -/
def mass (t : List (ℤ × ℕ)) : ℕ := (t.map fun a => a.1.natAbs).sum

private def low (t : List (ℤ × ℕ)) : ℤ := (t.map fun a => if a.2 = 0 then a.1 else 0).sum

private def high (t : List (ℤ × ℕ)) :=
  t.filterMap fun a => if a.2 = 0 then none else some (a.1, a.2 - 1)

private theorem low_bound (t : List (ℤ × ℕ)) : (low t).natAbs ≤ mass t := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    simp only [low, mass, List.map_cons, List.sum_cons] at *
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (by split <;> simp) ih)

private theorem high_bound (t : List (ℤ × ℕ)) : mass (high t) ≤ mass t := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    rcases a with ⟨c,_ | n⟩
    · simpa [high, mass] using ih.trans (Nat.le_add_left _ c.natAbs)
    · simpa [high, mass] using Nat.add_le_add_left ih c.natAbs

private theorem code_rec (t : List (ℤ × ℕ)) :
    code t = low t + 2 ^ 96 * code (high t) := by
  induction t with
  | nil => simp [code, low, high]
  | cons a t ih =>
    rcases a with ⟨c,_ | n⟩ <;>
      simp only [code, low, high, List.map_cons, List.sum_cons, List.filterMap_cons,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.mul_zero,
        Nat.shiftLeft_eq, Nat.mul_succ, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, pow_zero] at ih ⊢ <;>
      rw [ih] <;> ring

private theorem value_rec (f : ℕ → ℝ) (t : List (ℤ × ℕ)) :
    value f t = (low t : ℝ) * f 0 + value (fun i => f (i+1)) (high t) := by
  induction t with
  | nil => simp [value, low, high]
  | cons a t ih =>
    rcases a with ⟨c,_ | n⟩ <;>
      simp only [value, low, high, List.map_cons, List.sum_cons, List.filterMap_cons,
        Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Int.cast_add, Int.cast_zero] at ih ⊢ <;>
      rw [ih] <;> ring

private theorem smaller (t : List (ℤ × ℕ)) :
    ((high t).map Prod.snd).sum + (high t).length = (t.map Prod.snd).sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨c,_ | n⟩ <;> simp [high] at ih ⊢ <;> omega

private theorem equal_aux (n : ℕ) (s t : List (ℤ × ℕ))
    (size : (s.map Prod.snd).sum + (t.map Prod.snd).sum < n)
    (h : code s = code t) (m : mass s + mass t < 2 ^ 96) (f : ℕ → ℝ) :
    value f s = value f t := by
  induction n generalizing s t f with
  | zero => omega
  | succ n ih =>
    rw [code_rec s, code_rec t] at h
    have d : (2 : ℤ)^96 ∣ low s - low t :=
      ⟨code (high t) - code (high s), by rw [mul_sub]; linarith⟩
    have a : low s = low t := by
      apply sub_eq_zero.mp
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
      exact lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans
        (Nat.add_le_add (low_bound _) (low_bound _))) m
    rw [value_rec f s, value_rec f t, a]
    congr 1
    by_cases empty : (high s).length + (high t).length = 0
    · rw [List.length_eq_zero_iff.mp (show (high s).length = 0 by omega),
        List.length_eq_zero_iff.mp (show (high t).length = 0 by omega)]
    apply ih
    · have := smaller s
      have := smaller t
      omega
    · rw [a] at h
      exact mul_left_cancel₀ (by decide : (2 : ℤ)^96 ≠ 0) (add_left_cancel h)
    · exact lt_of_le_of_lt (Nat.add_le_add (high_bound _) (high_bound _)) m

/-- Two lists with equal integer code and combined mass below `2 ^ 96`
have equal value at every real function on the keys. -/
theorem equal (s t : List (ℤ × ℕ)) (h : code s = code t) (m : mass s + mass t < 2 ^ 96)
    (f : ℕ → ℝ) : value f s = value f t :=
  equal_aux _ s t (Nat.lt_succ_self _) h m f

/-- If every real value has absolute value at most `C`, the absolute value
of the weighted sum is at most the mass times `C`. -/
theorem bound (t : List (ℤ × ℕ)) (f : ℕ → ℝ) {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |value f t| ≤ mass t * C := by
  induction t with
  | nil => simp [value, mass]
  | cons a t ih =>
    simp only [value, mass, List.map_cons, List.sum_cons, Nat.cast_add, add_mul] at ih ⊢
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    rw [abs_mul, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

end MathlibExt.NielsenLengths.Packing
