/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ModularSchurNumberOneClass

/-! # Boundary checks for the one-class modular Schur number -/

open MetaMathlibExt

example : ∀ (l m : ℕ), 2 ≤ l → 2 ≤ m → ¬ l ≡ 1 [MOD m] →
    (modularSchurNumber m 1 l = 1 ↔ l = 2 ∨ m + 1 ≤ 2 * l) :=
  modularSchurNumber_one_eq_one_iff

-- For two summands all ones already give the other element, even with a large modulus.
example : ¬ IsSumFreeMod 101 2 ({1, 2} : Set ℤ) := by
  intro h
  exact h (fun _ => 1) (by simp) 2 (by simp) (by decide)

-- At the exact threshold all twos give 6 ≡ 1 (mod 5).
example : ¬ IsSumFreeMod 5 3 ({1, 2} : Set ℤ) := by
  intro h
  exact h (fun _ => 2) (by simp) 1 (by simp) (by decide)

-- Increasing the modulus to six makes the interval [1, 2] admissible with one color.
example : HasSumFreePartitionMod 6 1 3 2 := by
  refine ⟨fun _ => 0, fun j x hx y hy hmod => ?_⟩
  have bounds (i : Fin 3) : x i = 1 ∨ x i = 2 := by
    obtain ⟨a, ha, ha', _, heq⟩ := hx i
    omega
  obtain ⟨b, hb, hb', _, rfl⟩ := hy
  have h₀ := bounds 0
  have h₁ := bounds 1
  have h₂ := bounds 2
  rw [Fin.sum_univ_three] at hmod
  change (x 0 + x 1 + x 2) % 6 = (b : ℤ) % 6 at hmod
  omega

-- More than a full period of summands: neither endpoint (12 or 24) hits 1 or 2 modulo 7,
-- but three twos and nine ones sum to 15, which hits 1.
example : ¬ IsSumFreeMod 7 12 ({1, 2} : Set ℤ) := by
  intro h
  refine h (Fin.append (fun _ : Fin 3 => (2 : ℤ)) (fun _ : Fin 9 => 1)) ?_ 1 (by simp) ?_
  · decide
  · decide

-- On opposite sides of the threshold the Schur number itself changes status.
example : modularSchurNumber 5 1 3 = 1 ∧ modularSchurNumber 6 1 3 ≠ 1 := by
  constructor
  · exact (modularSchurNumber_one_eq_one_iff 3 5 (by decide) (by decide) (by decide)).2 (by decide)
  · intro h
    exact (by decide : ¬ (3 = 2 ∨ 6 + 1 ≤ 2 * 3))
      ((modularSchurNumber_one_eq_one_iff 3 6 (by decide) (by decide) (by decide)).1 h)

-- Without the noncongruence hypothesis even the singleton fails: 1 + 1 + 1 + 1 ≡ 1 (mod 3).
example : ¬ IsSumFreeMod 3 4 ({1} : Set ℤ) := by
  intro h
  exact h (fun _ => 1) (by simp) 1 (by simp) (by decide)
