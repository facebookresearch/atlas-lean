/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BatchedThresholdQueries
import Mathlib.Tactic

/-! # Adaptivity changes exact threshold-count accuracy

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.3, Proposition 2.25, pp. 24–25, discusses deterministic sampling lower bounds. The numbers below instead concern ordered binary threshold oracles. -/

open Cslib.Complexity.BatchedThresholdQueries
namespace BatchedThresholdQueriesTest

-- Three queries in a single batch give four outcomes, while three adaptive binary
-- queries distinguish all eight possible cut positions on a seven-point population.
example : ∀ s : Fin 8, run (search 7 1 [1,1,1] 0) s = s := by decide +kernel
example : run (search 7 2 [3] 0) 6 = 13/2 ∧ run (search 7 2 [3] 0) 7 = 13/2 := by decide +kernel
example (P : Program 7 [3]) : ∃ s ≤ 7, (1:ℚ)/2 ≤ |run P s - s| := by
  simpa [capacity] using (minimax 7 [3]).2 P

-- One plus three probes and two plus two probes have the same budget and round count,
-- but only the latter schedule is sufficient to recover every cut of an eight-point line.
example : ∀ s : Fin 9, run (search 8 1 [2,2] 0) s = s := by decide +kernel
example (P : Program 8 [1,3]) : ∃ s ≤ 8, (1:ℚ)/2 ≤ |run P s - s| := by
  simpa [capacity] using (minimax 8 [1,3]).2 P

-- At three probes the order, skipped queries and repeated entries are all visible at the
-- slot level, but the two equal probes cannot split the state into separate branches.
example : replies (N := 5) ![some 3,none,some 3] 3 = ∅ ∧
    replies (N := 5) ![some 3,none,some 3] 4 = {0,2} := by decide

end BatchedThresholdQueriesTest
