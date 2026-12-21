/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SharingNim
import Mathlib.Tactic

/-!
**Legal transfers, valuation parity, and nonzero nimbers.**
For the sorted triple $(0,1,3)$ the two distinct legal followers are $(1,1,2)$ and $(0,2,2)$.
They have nimbers zero and one, so the original has nimber two. The tests also compare
repeated-size boards with positive gaps twelve and twenty-four.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §§2–3, Theorems 1–2; the explicit option tests are derived here.
-/

namespace MathlibExtTest.GameTheory.SharingNim

open MathlibExt.GameTheory.SharingNim MetaMathlibExt.SpragueGrundy Finset

private abbrev terminal : Board := ⟨1, 0, 1⟩
private abbrev one : Board := ⟨0, 2, 0⟩
private abbrev two : Board := ⟨0, 1, 2⟩

private theorem terminal_value : nimber terminal = 0 := by
  rw [nimber_eq_iff, show (game terminal).moves terminal = ∅ by decide]; simp

private theorem one_value : nimber one = 1 := by
  rw [nimber_eq_iff, show (game one).moves one = {terminal} by decide]
  simp [terminal_value]

example : nimber two = 2 := by
  rw [nimber_eq_iff, show (game two).moves two = {terminal, one} by decide]
  simp [terminal_value, one_value]
  omega

-- Move four from nine to zero, passing the untouched pile of one; a transfer of five
-- would exceed the permitted bound for that pair.
example : let p : Board := ⟨0, 1, 8⟩
    (⟨1, 3, 1⟩ : Board) ∈ choices p .outer ∧ 2 * 5 > gap p .outer := by decide

example : IsP (game ⟨7, 0, 12⟩) ⟨7, 0, 12⟩ ∧ ¬ IsP (game ⟨3, 24, 0⟩) ⟨3, 24, 0⟩ := by
  have val (e : ℕ) : (2 ^ e * 3).factorization 2 = e := by
    rw [Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3), Nat.factorization_pow,
      Finsupp.smul_apply, Nat.prime_two.factorization_self]
    simp
  have first : (0 + 12 : ℕ).factorization 2 = 2 := val 2
  have second : (24 + 0 : ℕ).factorization 2 = 3 := val 3
  rw [losing_iff, losing_iff, first, second]; decide

example (a : ℕ) : IsP (game ⟨a, 0, 0⟩) ⟨a, 0, 0⟩ := (losing_iff a 0 0).mpr (by simp)

end MathlibExtTest.GameTheory.SharingNim
