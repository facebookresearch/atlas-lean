/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasureBranchEnergyBudget
import Mathlib.Tactic

/-! # Finite-depth ambiguity in binary erasure splits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, decoding setup, pp. 133–134; §2.2.3, Lemma 2.20, p. 22. Vadhan uses substitution decoding and an elementary nonnegative tail bound. The erasure split recurrence and its finite-depth energy estimate are derived here, not attributed as a theorem of the book. -/

open MathlibExt.InformationTheory.ErasureBranchEnergyBudget
namespace ErasureBranchEnergyBudgetTest
-- Starting at one half, the first synthetic erasure probabilities are one quarter and
-- three quarters. Mean erasure stays at one half; uncertainty drops from 1/4 to 3/16.
example : avg 1 id (1/2)=1/2 ∧ avg 1 (fun x ↦ x*(1-x)) (1/2) = 3/16 := by norm_num [avg]
end ErasureBranchEnergyBudgetTest
