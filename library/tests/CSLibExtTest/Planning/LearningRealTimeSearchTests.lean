/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.LearningRealTimeSearch

/-!
# Tests for learning real-time search in a corridor with a dead end

* $s = 5$, $w = 3$, ties broken away from the goal: the search is at the goal after $23$ steps and
  not before, and the dead end then has the values $6$.
* $s = 5$, $w = 3$, ties broken toward the goal: the search is at the goal after $17$ steps and not
  before, and the dead end then has the values $4$.
* $s = 1$ and any $w$: with ties broken away from the goal the search reaches the goal after
  $1 + 2w$ steps and not before; with ties broken toward the goal it is at the goal after $1$ step.
* Any $s$ and no dead end, $w = 0$: the search reaches the goal after $s$ steps and not before.

No example assumes a hypothesis.
-/

namespace CSLibExtTest.Planning.LearningRealTimeSearch

open Cslib.Planning.LearningRealTimeSearch

/-- With $s = 5$, $w = 3$ and ties broken away from the goal, the search is at the goal after $23$
steps and not before, and then the dead end $6, 7, 8$ has the values $6$. -/
example :
    (corridorStep (5 + 3) true)^[23] (5, fun x => if x ≤ 5 then x else 0) =
        (0, fun x => if x ≤ 5 then x else if x ≤ 5 + 3 then 6 else 0) ∧
      ∀ m < 23, ((corridorStep (5 + 3) true)^[m] (5, fun x => if x ≤ 5 then x else 0)).1 ≠ 0 :=
  corridorStep_away 5 3

/-- With $s = 5$, $w = 3$ and ties broken toward the goal, the search is at the goal after $17$
steps and not before, and then the dead end $6, 7, 8$ has the values $4$. -/
example :
    (corridorStep (5 + 3) false)^[17] (5, fun x => if x ≤ 5 then x else 0) =
        (0, fun x => if x ≤ 5 then x else if x ≤ 5 + 3 then 4 else 0) ∧
      ∀ m < 17, ((corridorStep (5 + 3) false)^[m] (5, fun x => if x ≤ 5 then x else 0)).1 ≠ 0 :=
  corridorStep_toward 5 3

/-- With $s = 1$ and ties broken away from the goal, the search reaches the goal after $1 + 2w$
steps and not before. -/
example (w : ℕ) :
    ((corridorStep (1 + w) true)^[1 + 2 * w] (1, fun x => if x ≤ 1 then x else 0)).1 = 0 ∧
      ∀ m < 1 + 2 * w,
        ((corridorStep (1 + w) true)^[m] (1, fun x => if x ≤ 1 then x else 0)).1 ≠ 0 := by
  obtain ⟨h1, h2⟩ := corridorStep_away 1 w
  rw [show 1 + 2 * w * ((1 + 1) / 2) = 1 + 2 * w by omega] at h1 h2
  exact ⟨by rw [h1], h2⟩

/-- With $s = 1$ and ties broken toward the goal, the search is at the goal after one step. -/
example (w : ℕ) :
    ((corridorStep (1 + w) false)^[1] (1, fun x => if x ≤ 1 then x else 0)).1 = 0 := by
  have h := (corridorStep_toward 1 w).1
  rw [show 1 + 2 * w * (1 / 2) = 1 by omega] at h
  rw [h]

/-- Without a dead end, $w = 0$, the search reaches the goal after $s$ steps and not before. -/
example (s : ℕ) :
    ((corridorStep (s + 0) true)^[s] (s, fun x => if x ≤ s then x else 0)).1 = 0 ∧
      ∀ m < s, ((corridorStep (s + 0) true)^[m] (s, fun x => if x ≤ s then x else 0)).1 ≠ 0 := by
  obtain ⟨h1, h2⟩ := corridorStep_away s 0
  rw [show s + 2 * 0 * ((s + 1) / 2) = s by omega] at h1 h2
  exact ⟨by rw [h1], h2⟩

end CSLibExtTest.Planning.LearningRealTimeSearch
