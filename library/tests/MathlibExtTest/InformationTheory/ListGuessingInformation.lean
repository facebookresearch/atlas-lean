/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ListGuessingInformation
import Mathlib.Tactic.NormNum

/-!
# Strict loss of two-guess success after forgetting a ternary observation

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.7(3), p. 206, asks about one-symbol predictions. This
example computes the two-symbol list optimum before and after erasing side information. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.ListGuessingInformation Finset

namespace ListGuessingInformationTest

/-- **Strict loss when three optimal rows are merged.** A uniform ternary secret is observed
exactly and then the entire observation is erased. A two-entry list succeeds with probability
one before erasure and exactly two thirds after erasure, although ties in the erased row allow
any pair. No single pair can contain the optimal guess from every parent row.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.7(3), p. 206, concerns single guesses; the numerical
list-guessing example and its exact strict loss are computed here. -/
theorem erase_ternary :
    let v := fun x y : Fin 3 ↦ if x = y then (1 / 3 : ℝ) else 0
    let erase := fun (_ : Fin 3) (_ : Unit) ↦ (1 : ℝ)
    value 2 v = 1 ∧ value 2 (garble v erase) = 2 / 3 := by
  intro v erase
  have hcard (r : Fin 3 → ℝ) : (best 2 r).card = 2 := by simpa using (ranked r 2).1
  have hm x : x ∈ best 2 (v x) := by
    by_contra hn
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (best 2 (v x)).card by rw [hcard]; decide)
    have hne : x ≠ y := fun he ↦ hn (he ▸ hy)
    have := (ranked (v x) 2).2 y hy x hn; norm_num [v, hne] at this
  constructor
  · simp only [value, v, Finset.sum_ite_eq, ite_eq_left (hm _)]; norm_num
  · have h (_z : Unit) (y : Fin 3) : garble v erase _z y = 1 / 3 := by simp [garble, erase, v]
    simp [value, h, hcard]; norm_num

end ListGuessingInformationTest
