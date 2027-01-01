/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RootSetProbeMinimax
import Mathlib.Tactic

/-! # Minimax identity probes without replacement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Lemma 2.4 and its univariate specialization, p. 14. Vadhan bounds error for a uniform point. The finite subset minimax game and its equality case are derived here; for univariate polynomials the allowed root sets are attained by products of linear factors. -/

open MathlibExt.Probability.RootSetProbeMinimax Finset
namespace RootSetProbeMinimaxTest
-- For four grid points, probing two distinct points misses a specified root triple on
-- three of the six probe pairs. Concentrating on a single pair can miss with certainty.
example : miss (range 4) 2 (fun _ ↦ 1) {0,1,2} = 3 ∧
    miss (range 4) 2 (fun T ↦ if T={0,1} then 6 else 0) {0,1,2} = 6 := by decide +kernel
end RootSetProbeMinimaxTest
