/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HybridMonotoneSeedRecoupling
import Mathlib.Tactic

/-! # Monotone recoupling of finite hybrid acceptance counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.1, multiple-sample hybrids, pp. 225–226. Vadhan compares test acceptance across neighboring hybrids. Optimal recoupling subject only to the individual level counts is proved here. -/

namespace HybridMonotoneSeedRecouplingTest
open MathlibExt.Probability.HybridMonotoneSeedRecoupling
example : ∃ (A : ℕ → Finset ℕ) (E : Finset ℕ), E ⊆ Finset.range 5 ∧ E.card ≤ 3 ∧
    (∀ i ≤ 2, A i ⊆ Finset.range 5 ∧ (A i).card = if i = 1 then 5 else 2) ∧
    ∀ i j, i ≤ j → j ≤ 2 → A i \ E ⊆ A j \ E := by
  apply (recouple 5 3 2 (fun i ↦ if i = 1 then 5 else 2) (by decide)
    (by intro i hi; split <;> decide)).2
  intro i j hij hj
  split <;> split <;> decide
end HybridMonotoneSeedRecouplingTest
