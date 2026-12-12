/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairRankingReadoutRegret
import Mathlib.Tactic

/-! # Pairwise distinguishing risk of score rankings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical difference using single-observation events. The ranking game on two independently sampled labels and its exact regret are proved here. -/

open MathlibExt.Probability.PairRankingReadoutRegret
namespace PairRankingReadoutRegretTest
-- A tie gives exactly half the available score even for disjoint point masses.
example : wins (fun i : Bool ↦ if i then 1 else 0) (fun j ↦ if j then 0 else 1) (fun _ ↦ 0)=1 := by
  norm_num [wins,Fintype.sum_bool]
end PairRankingReadoutRegretTest
