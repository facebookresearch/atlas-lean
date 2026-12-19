/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PushButtonSubtraction
import Mathlib.Tactic

/-!
**A skipped loss and the next block.** For caps $2,4$, the ordinary three-step spacing
would make heap ten lose, but pushing there wins. Heap eleven loses instead. For caps $3,5$
no collision occurs. Empty-heap tests distinguish the available-button and spent-button menus.

Source: E. Duchêne, M. Heinrich, U. Larsson and A. Parreau,
[*The switch operators and push-the-button games: a sequential compound over rulesets*](https://arxiv.org/pdf/1707.07966v2),
arXiv:1707.07966v2 (21 December 2017), §4.2, Theorem 4.2.4 and proof, p. 15; the checks
for the two cap pairs and the legal menus are derived here.
-/

namespace MathlibExtTest.GameTheory.PushButtonSubtraction

open MetaMathlibExt.SpragueGrundy PushButtonSubtraction

private theorem ten : period 2 4 = 10 := by
  classical
  have H : ∃ a : ℕ, 4 + 1 ∣ (2 + 1) * a + 1 := ⟨3, by decide⟩
  have first : Nat.find H = 3 := (Nat.find_eq_iff H).mpr ⟨by decide,
    fun n hn => by interval_cases n <;> decide⟩
  rw [period, dite_eq_left H, first]

example (n : ℕ) : IsP (game 2 4 (n, true)) (n, true) ↔ n % 10 % 3 = 1 := by
  rw [live_isP_iff (by decide) (by decide), ten]

example : ¬ IsP (game 2 4 (10, true)) (10, true) ∧ IsP (game 2 4 (11, true)) (11, true) := by
  rw [live_isP_iff (by decide) (by decide), live_isP_iff (by decide) (by decide), ten]
  decide

example (n : ℕ) : IsP (game 3 5 (n, true)) (n, true) ↔ n % 4 = 1 := by
  have H : ¬ ∃ a : ℕ, 5 + 1 ∣ (3 + 1) * a + 1 := by omega
  rw [live_isP_iff (by decide) (by decide), period, dite_eq_right H, Nat.mod_mod]

-- At ten, pushing changes the outcome without altering the heap. Once spent there is no
-- second button, and an empty post-switch heap has no options at all.
example : (10, false) ∈ (game 2 4 (10, true)).moves (10, true) ∧
    IsP (game 2 4 (10, false)) (10, false) :=
  ⟨by decide, (spent_isP_iff ..).mpr (by decide)⟩

example (k h : ℕ) : (game k h (0, true)).moves (0, true) = {(0, false)} ∧
    (game k h (0, false)).moves (0, false) = ∅ := by simp [game]

end MathlibExtTest.GameTheory.PushButtonSubtraction
