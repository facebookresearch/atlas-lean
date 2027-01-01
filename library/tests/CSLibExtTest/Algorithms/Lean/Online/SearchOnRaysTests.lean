/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.SearchOnRays
import Mathlib.Tactic.NormNum

/-!
# Tests for searching on several rays

* With two rays, the first reach and the ratio are those of the search in two directions, and the
  turning points $2^i$ have ratio at most $9$.
* With three rays, the turning points $(3/2)^i$ have ratio at most $29/2$; with the turning points
  $2^i$, the target at the distance $2$ on the ray $0$ is found on the trip $3$ after a walk of $16$.
* With three rays, every strategy that visits the rays in cyclic order, each trip going farther than
  the previous trip on its ray, needs a walk of more than $14 d$ for some target at a distance
  $d \ge 1$, or never finds it.

The last example assumes turning distances $x_i \ge 0$ with $x_i < x_{i+3}$; every other hypothesis
is proved.
-/

open Cslib.Algorithms.Lean.Online
open Cslib.Algorithms.Lean.Online.SearchOnRays

namespace CSLibExtTest.Algorithms.Lean.Online.SearchOnRays

-- Two rays: the first reach is that of the search in two directions.
example (x : ℕ → ℝ) (s : Fin 2) (d : ℝ) (n : ℕ) :
    IsFirstReach 2 x s d n ↔ SearchInTwoDirections.IsFirstReach x s d n :=
  Iff.rfl

-- Two rays: the ratio is that of the search in two directions.
example (x : ℕ → ℝ) (c : ℝ) : HasRatio 2 x c ↔ SearchInTwoDirections.HasRatio x c :=
  Iff.rfl

-- Two rays: the best turning points `2 ^ i` have ratio at most `9`.
example : HasRatio 2 (fun t => (2 : ℝ) ^ t) 9 := by
  have h := (best_base (m := 2) le_rfl).2.2
  norm_num at h
  exact h

-- Three rays: the best turning points `(3 / 2) ^ i` have ratio at most `29 / 2`.
example : HasRatio 3 (fun t => (3 / 2 : ℝ) ^ t) (29 / 2) := by
  have h := (best_base (m := 3) (by norm_num)).2.2
  norm_num at h
  exact h

-- Three rays, turning points `2 ^ i`: the target at the distance `2` on the ray `0` is found on the
-- trip `3`, after a walk of `16`.
example : IsFirstReach 3 (fun t => (2 : ℝ) ^ t) 0 2 3 ∧
    SearchInTwoDirections.walkLength (fun t => (2 : ℝ) ^ t) 2 3 = 16 := by
  have h := (geometric (m := 3) (b := 2) (by norm_num)).2.1 0 2 (by norm_num) (by norm_num)
  norm_num at h
  exact h

-- Three rays: no strategy of this kind has ratio at most `14`.
example (x : ℕ → ℝ) (hx : ∀ a, 0 ≤ x a) (hfar : ∀ a, x a < x (a + 3)) :
    ∃ (r : Fin 3) (d : ℝ), 1 ≤ d ∧
      ∀ n, IsFirstReach 3 x r d n → 14 * d < SearchInTwoDirections.walkLength x d n :=
  no_ratio_below (by norm_num) x hx hfar (by norm_num)

end CSLibExtTest.Algorithms.Lean.Online.SearchOnRays
