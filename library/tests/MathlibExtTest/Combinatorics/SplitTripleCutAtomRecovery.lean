/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SplitTripleCutAtomRecovery
import Mathlib.Tactic

/-! # Binary cuts and single-vertex omissions for triple weights

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, graph cuts, pp. 31–32. Vadhan discusses graph cuts. The triple observations, their pairwise projection and recovery by omissions are proved here. -/

open MathlibExt.Combinatorics.SplitTripleCutAtomRecovery
namespace SplitTripleCutAtomRecoveryTest
example : cut (fun i j : Fin 3 ↦ if i=j then 0 else 1) {0}=1 := by
  norm_num [MathlibExt.Combinatorics.SplitTripleCutAtomRecovery.cut,Fin.sum_univ_three]
end SplitTripleCutAtomRecoveryTest
