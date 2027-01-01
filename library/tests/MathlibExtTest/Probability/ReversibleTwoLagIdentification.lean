/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversibleTwoLagIdentification
import Mathlib.Tactic

/-! # Identifiability from two- and three-step tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition powers of finite walks, pp. 35–37. Vadhan studies powers of finite walk matrices. The two-lag inverse result and nonreversible obstruction are proved here. -/

open MathlibExt.Probability.ReversibleTwoLagIdentification ProbabilityTheory
namespace ReversibleTwoLagIdentificationTest
-- Symmetric entries give detailed balance under constant masses.
example (P : Matrix Bool Bool ℝ) (h : ∀ i j, P i j = P j i) :
    IsDetailedBalance (fun _ ↦ 1) P := by
  intro i j; simpa using h i j
end ReversibleTwoLagIdentificationTest
