/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.ProbabilisticProgram
public import CSLibExt.Languages.IMP.ProbabilisticProgramRuntime

/-!
# Probabilistic programs with a run-time model: demonic one-step cost

The demonic one-step cost of a command of the proved `Cslib.IMP.ProbabilisticProgram` model,
after Kaminski, Katoen, Matheja and Olmedo, ESOP 2016, Section 2.
-/

@[expose] public section

namespace Cslib.IMP.ProbabilisticProgram

/-- **Demonic one-step cost.** The cost of one costed `step` of command `c` in state `σ` with
continuation stack `pending`, plus the continuation cost `f`, resolved demonically: the
immediate cost plus the supremum, over the alternatives the step offers the scheduler, of the
expected value of `f` under each alternative. Here `f` sends abort (`none`) and each normal
successor (`some (σ', todo)`) to its run-time. For `□` the source states: "we take a demonic
view where we assume that out of C₁ and C₂ we execute the program with the greatest run–time"
(Section 2, p. 5 of the author copy).

Source: B. L. Kaminski, J.-P. Katoen, C. Matheja and F. Olmedo, "Weakest precondition
reasoning for expected run-times of probabilistic programs", *Programming Languages and
Systems (ESOP 2016)*, LNCS 9632, Springer, 2016, pp. 364–389,
doi 10.1007/978-3-662-49498-1_15, extended version arXiv:1601.01001v2, Section 2. -/
noncomputable def demonicStepCost {Var Val : Type*} [DecidableEq Var]
    (c : ProbabilisticProgram Var Val) (σ : Var → Val)
    (pending : List (ProbabilisticProgram Var Val))
    (f : Option ((Var → Val) × List (ProbabilisticProgram Var Val)) → ENNReal) :
    ENNReal :=
  let s := c.step σ pending
  (s.1 : ENNReal) + ⨆ alt ∈ s.2, ∑' x, alt x * f x

end Cslib.IMP.ProbabilisticProgram
