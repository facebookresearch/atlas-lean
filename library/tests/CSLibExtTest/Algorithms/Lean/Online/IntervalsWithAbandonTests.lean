/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.IntervalsWithAbandon

/-!
# Tests for intervals arriving online

* On the arrivals $[0, 3), [1, 2), [2, 4), [3, 5)$ the rule that may abandon drops $[0, 3)$ for
  $[1, 2)$, completes it, keeps $[2, 4)$ against $[3, 5)$ and completes it: two intervals, the
  most pairwise compatible ones.
* Every rule that never abandons, here the rule that takes every interval it can, completes at most
  one interval on some arrivals with $3$ pairwise compatible intervals.

Every hypothesis of the statements is proved.
-/

open Cslib.Algorithms.Lean.TimeM Cslib.Algorithms.Lean.Online.IntervalsWithAbandon

namespace CSLibExtTest.Algorithms.Lean.Online.IntervalsWithAbandon

-- The run on 4 intervals.
example : completed [((0 : ℕ), 3), (1, 2), (2, 4), (3, 5)] = [(1, 2), (2, 4)] := by decide

-- No family of compatible intervals of these arrivals has more than two elements.
example (ys : List (ℕ × ℕ)) (hys : ys.Subperm [(0, 3), (1, 2), (2, 4), (3, 5)])
    (hpw : ys.Pairwise (IntervalCompatible Prod.fst Prod.snd)) : ys.length ≤ 2 := by
  have h := (completed_spec (L := [((0 : ℕ), 3), (1, 2), (2, 4), (3, 5)]) (by decide)
    (by decide)).2.2 ys hys hpw
  rwa [show completed [((0 : ℕ), 3), (1, 2), (2, 4), (3, 5)] = [(1, 2), (2, 4)] by decide] at h

-- The rule that takes every interval it can.
example : ∃ L : List (ℝ × ℝ), (L.Pairwise fun a b => a.1 ≤ b.1) ∧ (∀ a ∈ L, a.1 < a.2) ∧
    (∃ ys : List (ℝ × ℝ), ys.Subperm L ∧ ys.Pairwise (IntervalCompatible Prod.fst Prod.snd) ∧
      ys.length = 3) ∧ accepted (fun _ _ => true) L ≤ 1 :=
  exists_accepted_le_one _ (by decide)

end CSLibExtTest.Algorithms.Lean.Online.IntervalsWithAbandon
