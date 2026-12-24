/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.SimpleRank
import Mathlib.Tactic

/-!
**A repair that displaces a partner, and a tempting non-repair.**
In a two-by-two market all lists put zero first. Initially only proposer one is assigned,
to receiver zero. Both receivers would take proposer zero. Choosing receiver zero releases
the old partner and preserves simplicity. Choosing receiver one instead gives a matching
blocked by two assigned participants. Thus merely finding a willing receiver is not enough.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, for the simple-matching question;
the displacement, nonfavorite and unequal-size examples are checked here. -/

namespace MathlibExtTest.GameTheory.Matching.SimpleRank

open MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.SimpleRank

private def order (n : ℕ) : StrictTotalOrder (Fin n) where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  total := fun ne => lt_or_gt_of_ne ne

private abbrev same := fun _ : Fin 2 => order 2
private instance (i : Fin 2) (a b : Option (Fin 2)) : Decidable ((withSingleLast (same i)).lt a b) :=
  match a, b with
  | some x, some y => inferInstanceAs (Decidable (x < y))
  | some _, none => isTrue trivial
  | none, _ => isFalse id

private abbrev initial := PEquiv.single (1 : Fin 2) (0 : Fin 2)
private theorem free : initial 0 = none := by decide

private theorem simple : Simple same same initial := by
  intro a b; fin_cases a <;> fin_cases b <;> decide

private abbrev good := reassign initial 0 0 free
private abbrev wrong := reassign initial 0 1 free

example : good 0 = some 0 ∧ good 1 = none ∧ Simple same same good ∧
    potential same good < potential same initial := by
  have step : Repair same same initial good := by
    refine ⟨0, 0, free, by decide, ?_, rfl⟩
    intro y _; change ¬ y < 0; exact Fin.not_lt_zero _
  exact ⟨by decide, by decide, repair_descent simple step⟩

example : ¬ Simple same same wrong := by
  intro s
  have eq := s 0 0 (by decide) (by decide)
  exact (by decide : wrong 0 ≠ none) eq

example : potential (fun _ : Fin 3 => order 2) (⊥ : Fin 2 ≃. Fin 3) = 6 := by
  rw [empty_budget]; decide

example : potential (fun _ : Fin 0 => order 2) (⊥ : Fin 2 ≃. Fin 0) = 0 := by
  rw [empty_budget]; decide

end MathlibExtTest.GameTheory.Matching.SimpleRank
