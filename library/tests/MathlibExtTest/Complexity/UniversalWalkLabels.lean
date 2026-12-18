/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniversalWalkLabels
import Mathlib.Tactic

namespace UniversalWalkLabelsTest
open Complexity.UniversalWalkLabels Finset

-- The two graphs have opposite labels for moving. Words for the graphs separately would
-- not be a universal traversal sequence: no one-letter word works in both graphs.
private def move (graph x label : Bool) := if label = graph then !x else x

example : (∀ g x y, Visits (move g) y x [false,true]) ∧
    ¬ ∃ a, ∀ g x y, Visits (move g) y x [a] := by
  constructor
  · intro g x y; cases g <;> cases x <;> cases y <;> simp [Visits,move]
  · rintro ⟨a,ha⟩; have h := ha (!a) false true; cases a <;> simp [Visits,move] at h

-- Here one uniform label hits each specified target with probability at least one half.
-- The finite-family bound supplies a single four-label word, without a stationarity assumption.
example : ∃ w : List Bool, w.length = 4 ∧ ∀ g x y, Visits (move g) y x w := by
  classical
  have H (g x y : Bool) : (univ.filter fun w : Fin 1 → Bool ↦
      ¬ Visits (move g) y x (List.ofFn w)).card ≤ 1 := by
    have eq (g x y : Bool) (w : Fin 1 → Bool) : ¬ Visits (move g) y x (List.ofFn w) ↔
        (x != y && move g x (w 0) != y) = true := by
      rw [List.ofFn_succ]; simp [Visits,Bool.and_eq_true]
    simp_rw [eq]; revert g x y; decide +kernel
  simpa using universal move (t := 1) (B := 1) (k := 4) H (by decide)

end UniversalWalkLabelsTest
