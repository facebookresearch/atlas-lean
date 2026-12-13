/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledTiltMarginalAmplification
import Mathlib.Tactic

/-! # Variation amplification hidden by pooling tilted panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite probability laws by statistical difference. The reverse quantitative control for a shared label reweighting is local. -/

namespace PooledTiltMarginalAmplificationTest
open Finset

-- Two adjacent-pair panels: one unit of change inside each, only the endpoints visible.
example : let E : Fin 3 → Fin 2 → ℝ := ![![-1,0],![1,-1],![0,1]]
    (∑ i,∑ j,|E i j|) = 2*(∑ i,|∑ j,E i j|) := by norm_num [Fin.sum_univ_succ]

end PooledTiltMarginalAmplificationTest
