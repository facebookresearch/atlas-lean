/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CorrelatedDeletionCommutation
import Mathlib.Tactic

/-! # Exchanging a subset filter with correlated deletions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares laws via their event probabilities. The criterion for exchanging a deletion filter with a mask menu is derived here. -/

namespace CorrelatedDeletionCommutationTest
open MathlibExt.Probability.CorrelatedDeletionCommutation Finset

-- Name 2 is forced by the pair, not by either of its members alone.
example : let masks : Finset (Finset ℕ) := {{0,1,2},{0},{1}}
    core masks {0,1} {0,1,2,3} = {0,1,2} ∧ core masks {0} {0,1,2,3} = {0} := by decide

end CorrelatedDeletionCommutationTest
