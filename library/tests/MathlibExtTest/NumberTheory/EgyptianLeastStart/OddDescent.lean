/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.OddDescent
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.NormNum

/-!
# A constant modulus with one available denominator per stage
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example {t : ℕ} (ht : 10000 ≤ t) :
    ∃ s : Finset ℕ, (∀ n ∈ s, 2 * t < n) ∧
      (t : ℚ) * (1 / 1000 - ∑ n ∈ s, (1 : ℚ) / n) < 1 := by
  let A := (4 * t).factorial
  have hd : 1000 ∣ A := Nat.dvd_factorial (by decide) (by omega)
  have hr : ∃ z : ℤ, (A : ℚ) * (1 / 1000) = z := by
    refine ⟨↑(A / 1000), ?_⟩
    rw [Int.cast_natCast, Nat.cast_div_charZero hd, mul_one_div]
    norm_num
  have ha : 0 < A := Nat.factorial_pos _
  have h := odd_descent ht (fun _ => A) (fun u n => n = 2 * t + u)
    (fun _ => ha) (fun _ => dvd_refl _)
    (fun _ _ _ h k => by omega)
    (fun u _ _ ho => by
      have hu := ho.1
      exact ⟨rfl, 2 * t + (u + 1), rfl, Nat.dvd_factorial (by omega) (by omega),
        by omega, by omega⟩)
    (fun _ _ _ _ _ => ⟨∅, by simp, by simp [Nat.div_self ha], by simp⟩)
    (by norm_num : (1 : ℚ) / 2000 ≤ 1 / 1000) le_rfl hr
  obtain ⟨s, hs, _, _, hsmall⟩ := h
  refine ⟨s, fun n hn => ?_, hsmall⟩
  obtain ⟨v, hv, _, rfl⟩ := hs n hn
  omega
