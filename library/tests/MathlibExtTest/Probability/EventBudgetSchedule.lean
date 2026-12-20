/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EventBudgetSchedule
import Mathlib.Tactic

/-!
# Compare likelihood schedules from their terminal event envelopes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169.
-/

namespace EventBudgetScheduleTest
open MathlibExt.Probability.EventBudgetSchedule

-- The endpoint cap product is six in both experiments. Interchanging the caps
-- reverses which intermediate prefix is available, so neither envelope dominates.
example : ¬ (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ y, reachable [2,3] x y →
    ∃ z, reachable [3,2] x z ∧ y ≤ z) := by
  intro h
  have eq := (domination [3,2] [2,3] (by norm_num) (by norm_num) (by norm_num)).mp h
  obtain ⟨a,b,split,prod⟩ := eq [3] [2] rfl
  cases a with
  | nil => norm_num at prod
  | cons c a =>
    obtain ⟨cc,tail⟩ := List.cons.inj split
    subst c
    cases a with
    | nil => norm_num at prod
    | cons d a =>
      obtain ⟨dd,last⟩ := List.cons.inj tail
      subst d
      have rest : a=[] := (List.append_eq_nil_iff.mp last.symm).1
      subst a; norm_num at prod

end EventBudgetScheduleTest
