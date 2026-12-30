/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ConstantWeightConsensusRegret
import Mathlib.Tactic

/-! # Fixed-weight Hamming consensus

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4, pp. 133–134. Vadhan defines Hamming distance and studies decoding radius. This sum-of-distances consensus problem imposes a cardinality constraint instead and is derived here. -/

open MathlibExt.InformationTheory.ConstantWeightConsensusRegret Finset
namespace ConstantWeightConsensusRegretTest
-- The frequent word has ones at positions zero and one. With weight constrained to one,
-- either of these positions is optimal; using position two adds two units of loss.
private def w (b : Bool) : ℝ := if b then 2 else 1
private def x (b : Bool) (i : Fin 3) := if b then decide (i ≠ 2) else decide (i=2)
example : loss w x {0} = 4 ∧ loss w x {1} = 4 ∧ loss w x {2} = 6 := by
  norm_num [loss,w,x,Fin.sum_univ_succ,Fintype.sum_bool]
end ConstantWeightConsensusRegretTest
