/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.AdaptiveHittingMinimax
import Mathlib.Tactic

/-! # Seed integrality and the adaptive hitting risk

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §3.6, Problem 3.9, p. 77, asks about dense-set hitting. The concrete seed obstruction and two-error calibration below test the separate finite minimax statements. -/

open Finset Cslib.Complexity.AdaptiveHittingMinimax
namespace AdaptiveHittingMinimaxTest

-- Two probes against two marks in five positions miss on exactly three of ten masks.
-- An empty-intersection acceptance probability 3/13 equalizes the two errors at 3/13.
example : avoid 5 2 2 = 3/10 ∧ (1-(3/13:ℚ))*avoid 5 2 2 = 3/13 := by decide +kernel

-- There are only four seeds: no family of two-probe masks can be optimal on every
-- single marked position. The obstruction counts seeds, not masks up to repetition.
example (T : Fin 4 → Finset (Fin 5)) (ht : ∀ i, (T i).card = 2) :
    ¬ ∀ M ∈ masks (Fin 5) 1, ((univ.filter fun r ↦ Disjoint (T r) M).card : ℚ) / 4 ≤ 3/5 := by
  intro h
  have bad := divisibility T 1 2 (by decide) ht (by simpa [avoid] using h)
  norm_num [Nat.choose] at bad

private def repeated : Cslib.Complexity.AdaptiveHittingMinimax.Tree (Fin 4) := .ask 2 fun b ↦
  if b then .leaf 1 else .ask 2 fun c ↦ if c then .leaf 1 else .leaf (1/3)

-- The negative transcript queries the same coordinate twice, but has one distinct probe.
example : inspected repeated = {2} ∧ run repeated {0,1} = 1/3 ∧ run repeated {2} = 1 := by decide +kernel

-- At the endpoints, all coordinates suffice against any nonempty target and no probes
-- give no advantage over the final coin. These equalities use the inclusive target size.
example : avoid 5 5 1 = 0 ∧ avoid 5 0 3 = 1 ∧ avoid 5 2 0 = 1 := by decide +kernel

end AdaptiveHittingMinimaxTest
