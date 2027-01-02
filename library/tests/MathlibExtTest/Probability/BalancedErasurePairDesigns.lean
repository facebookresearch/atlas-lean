/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BalancedErasurePairDesigns
import Mathlib.Tactic

/-! # Robust pair exposure under selective erasure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan defines sampling guarantees for arbitrary bounded tests. Our detector keeps a preferred endpoint of a pair and its selective gain depends on cut exposure. -/

namespace BalancedErasurePairDesignsTest
open MathlibExt.Probability.BalancedErasurePairDesigns

example : let w := fun i j : Fin 4 ↦ (if i=0 then (5:ℝ) else 1)+(if j=0 then 5 else 1)
    cross w {0}=18 ∧ cross w {0,1}=16 := by
  intro w
  have h : (Finset.univ:Finset (Fin 4)) \ {0}={1,2,3} := by decide
  have k : (Finset.univ:Finset (Fin 4)) \ {0,1}={2,3} := by decide
  norm_num [MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity,h,k,w,
    Finset.sum_insert]

end BalancedErasurePairDesignsTest
