/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.TeamTradingCycles
import Mathlib.Tactic

/-!
**Two owners exchange both players; one top gain can compensate for a loss.**
Initially one team owns labels zero and one and the other owns two and three. They want
opposite ends of the ranking, so each obtains the other's entire roster through seat TTC.
A separate test distinguishes lexicographic comparison from improving both seat assignments.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, requests a team-level stability
notion and algorithm. These two-player rosters and comparison tests are supplied here. -/

namespace MathlibExtTest.GameTheory.Matching.TeamTradingCycles

open MathlibExt.Order MathlibExt.GameTheory.Matching.TeamTradingCycles Finset

private def owner (i : Fin 4) : Bool := decide (2 ≤ i.val)

private def pref (t : Bool) : StrictTotalOrder (Fin 4) where
  lt i j := if t then i < j else j < i
  irrefl i := by cases t <;> simp
  trans := by cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  total := by cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private def best (t : Bool) : Finset (Fin 4) := if t then {0, 1} else {2, 3}
private def start (t : Bool) : Finset (Fin 4) := if t then {2, 3} else {0, 1}

private theorem reversal (t : Bool) : roster owner Fin.revPerm t = best t := by
  ext i; rw [mem_roster]; revert t i; decide

private theorem initial (t : Bool) : roster owner (Equiv.refl _) t = start t := by
  ext i; rw [mem_roster]; revert t i; decide

example (t : Bool) : roster owner (allocation owner pref) t = best t := by
  have compare (u : Bool) (S : Finset (Fin 4)) (size : S.card = 2) :
      best u = S ∨ Better (pref u) (best u) S := by
    revert u S; unfold Better; change ∀ u (S : Finset (Fin 4)), S.card = 2 → best u = S ∨
      ∃ g ∈ best u, g ∉ S ∧ ∀ l ∈ S, l ∉ best u → (if u then g < l else l < g)
    decide
  have all (u : Bool) := compare u (roster owner (allocation owner pref) u) (by
    rw [roster_card, initial]; cases u <;> decide)
  have h := no_joint_gain owner pref Fin.revPerm (fun u => (reversal u).symm ▸ all u) t
  exact h.symm.trans (reversal t)

example : Better (pref true) {0, 3} {1, 2} ∧
    ¬ ∃ f : Fin 4 → Fin 4, (∀ l ∈ ({1, 2} : Finset (Fin 4)), f l ∈ ({0, 3} : Finset (Fin 4)) ∧
      f l ≤ l) ∧ f 1 ≠ f 2 := by
  constructor
  · refine ⟨0, by decide, by decide, ?_⟩
    change ∀ l ∈ ({1, 2} : Finset (Fin 4)), l ∉ ({0, 3} : Finset (Fin 4)) → 0 < l; decide
  · rintro ⟨f, h, ne⟩; have one := h 1 (by decide); have two := h 2 (by decide)
    simp only [mem_insert, mem_singleton] at one two; omega

end MathlibExtTest.GameTheory.Matching.TeamTradingCycles
