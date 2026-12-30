/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.RationalBase
import Mathlib.Tactic.NormNum

/-!
# Tests of rational bases

Check integer representatives at a negative base. In the positive base 5/3, two positive
multiples of 2 change sign in the digit set. In the negative base −3/2 none do.
-/

open Polynomial

namespace RationalBase

private theorem coprime_neg : IsCoprime (3 : ℤ) (-2) := ⟨1, 1, by decide⟩

example :
    let α := (3 : ℚ) / (-2)
    let R := (eval₂RingHom (Int.castRingHom ℚ) α).range
    let x : R := ⟨α, X, by simp⟩
    let J := Ideal.span ({x} : Set R)
    (2 : R ⧸ J) = -1 := by
  intro α R x J
  obtain ⟨e, he⟩ := exists_residue_equiv (by decide) coprime_neg
  have h : e (2 : ℤ) = e (-1 : ℤ) := congrArg e (by decide)
  rw [he, he, map_intCast, map_intCast] at h
  norm_num at h
  exact h

example : ∃ (n : ℕ) (d : Fin (n + 1) → ℤ), (∀ i, d i ∈ ({0, 1, -3, 3, -1} : Set ℤ)) ∧
    (-3 : ℚ) = ∑ i, (d i : ℚ) * (5 / 3 : ℚ) ^ i.val := by
  have hc : IsCoprime (5 : ℤ) 3 := ⟨-1, 2, by decide⟩
  obtain ⟨n, d, hd, he⟩ := exists_digit_expansion (by decide) (by decide) hc (by decide) (-1)
  refine ⟨n, d, fun i => ?_, by norm_num at he; exact he⟩
  obtain ⟨r, ⟨hr, hr'⟩, h⟩ := hd i
  rw [← h]
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

example (k : ℤ) : ∃ (n : ℕ) (d : Fin (n + 1) → ℤ), (∀ i, 0 ≤ d i ∧ d i < 3) ∧
    (k : ℚ) * (-2) = ∑ i, (d i : ℚ) * (3 / (-2) : ℚ) ^ i.val := by
  obtain ⟨n, d, hd, he⟩ := exists_digit_expansion (by decide) (by decide) coprime_neg (by decide) k
  refine ⟨n, d, fun i => ?_, by push_cast at he; exact he⟩
  obtain ⟨r, hr, h⟩ := hd i
  rw [← h]
  dsimp only
  rw [ite_eq_right (by omega)]
  exact hr

end RationalBase
