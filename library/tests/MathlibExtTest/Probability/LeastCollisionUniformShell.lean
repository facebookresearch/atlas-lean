/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LeastCollisionUniformShell
import Mathlib.Tactic

/-! # Collision minimum on a variation shell

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, Definition 6.7, p. 171. Vadhan defines statistical distance and relates collision probability to Rényi entropy. The sharp variation-shell minimization is proved here. -/

open MathlibExt.Probability.LeastCollisionUniformShell
namespace LeastCollisionUniformShellTest
-- On two atoms, moving one quarter from uniform creates the two levels 3/4 and 1/4.
example : levels ({true} : Finset Bool) (1/4) (1/2) true=3/4 ∧
    levels ({true} : Finset Bool) (1/4) (1/2) false=1/4 := by norm_num [levels,Finset.card_compl]
end LeastCollisionUniformShellTest
