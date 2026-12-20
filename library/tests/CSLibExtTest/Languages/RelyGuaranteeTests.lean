/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.RelyGuarantee

/-! # Tests for rely-guarantee commands and their small-step semantics -/

namespace CSLibExtTest.Languages.RelyGuarantee

open Cslib.Languages.RelyGuarantee

private def incr : Command Nat := .basic (· + 1)

-- A basic command terminates in one step with its transformer applied.
example : ProgramStep (some incr, 3) (none, 4) := .basic _ 3

-- A sequence runs its first command and then continues with the second.
example : ProgramSteps (some (.seq incr incr), 3) (none, 5) :=
  .tail (.tail (.refl _) (.seqDone (.basic _ 3))) (.basic _ 4)

-- A loop whose guard fails terminates without changing the state.
example : ProgramStep (some (.whileDo ∅ incr), 7) (none, 7) := .whileFalse (fun h => h)

-- Await runs its body atomically to termination.
example : ProgramStep (some (.await Set.univ (.seq incr incr)), 0) (none, 2) :=
  .await trivial (.tail (.tail (.refl _) (.seqDone (.basic _ 0))) (.basic _ 1))

-- Finite executions agree with the reflexive-transitive closure of a step.
example :
    Relation.ReflTransGen ProgramStep (some (.seq incr incr), 3)
      ((none : Option (Command Nat)), 5) :=
  programSteps_iff.mp (.tail (.tail (.refl _) (.seqDone (.basic _ 3))) (.basic _ 4))

-- A parallel step advances one component and keeps the others.
example : parallelStep ([some incr, none], 0) ([none, none], 1) :=
  by unfold parallelStep; exact ⟨[], [none], some incr, none, rfl, rfl, .basic _ 0⟩

-- A basic step followed by termination is a sequential computation.
example : [(some incr, 3), ((none : Option (Command Nat)), 4)] ∈
    (relyGuaranteeTraceModel Nat).sequential.computation :=
  ((relyGuaranteeTraceModel Nat).sequential.computation_iff _).mpr
    ⟨by simp, .cons_cons (Or.inl (.basic _ 3)) (.singleton _)⟩

-- Every assertion is stable under the identity rely.
example (p : Set Nat) : (relyGuaranteeTraceModel Nat).stable p {x | x.1 = x.2} :=
  ((relyGuaranteeTraceModel Nat).stable_iff _ _).mpr fun s t hs (h : s = t) => h ▸ hs

end CSLibExtTest.Languages.RelyGuarantee
