/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.VerificationCommandContracts

/-!
# Tests for the verification encoding of procedure contracts
-/

open FirstOrder FirstOrder.Language Cslib.ProgramLogic.VerificationCommands

namespace CSLibExtTest.ComputerScience.VerificationCommandContracts

attribute [local instance] Language.emptyStructure

private abbrev copyInput : Command Language.empty Bool := .assign true (.var false)

private theorem copyInput_noWrite : copyInput.DoesNotWrite false := by
  simp [Command.DoesNotWrite]

private abbrev sameValue : Language.empty.Formula Bool :=
  (Term.var false).equal (Term.var true)

-- For `y := p(y)`, the argument in the assignment is the original caller variable.
example (P : Language.empty.Formula Unit) :
    (procedureContractChecks P sameValue false true copyInput copyInput_noWrite () (.var ())).1 =
      .seq (.assign none (.var (some ())))
        (.seq (.assert (P.relabel fun _ => none))
          (.seq (.havoc (some ())) (.assume ((Term.var none).equal (.var (some ())))))) := rfl

-- The body check accepts copying the input to the result under an equality postcondition.
example : (procedureContractChecks ⊤ sameValue false true copyInput copyInput_noWrite
    () (.var ())).2 := by
  simp [procedureContractChecks, ExecutionSemantics.safe_iff, ExecutionSemantics.seq_iff,
    ExecutionSemantics.assign_iff, ExecutionSemantics.assume_iff, ExecutionSemantics.assert_iff,
    Formula.realize_relabel]

-- A feasible body returning normally cannot satisfy a false postcondition.
example : ¬ (procedureContractChecks ⊤ ⊥ false true copyInput copyInput_noWrite () (.var ())).2 := by
  intro check
  have h := check (fun _ => 0)
  simp [ExecutionSemantics.safe_iff, ExecutionSemantics.seq_iff, ExecutionSemantics.assign_iff,
    ExecutionSemantics.assume_iff, ExecutionSemantics.assert_iff, Formula.realize_relabel] at h

-- Even when the precondition holds, the check does not require a successful execution.
example : (procedureContractChecks (L := Language.empty) ⊤ ⊥ false true (.assume ⊥) trivial
    () (.var ())).2 := by
  simp [procedureContractChecks, ExecutionSemantics.safe_iff, ExecutionSemantics.seq_iff,
    ExecutionSemantics.assume_iff, Formula.realize_relabel]

-- A write to the input slot is excluded even if it copies the input to itself.
example : ¬ (Command.seq copyInput (.assign false (.var false))).DoesNotWrite false := by
  simp [Command.DoesNotWrite]

example : ¬ (Command.choice (.havoc false) copyInput).DoesNotWrite false := by
  simp [Command.DoesNotWrite]

end CSLibExtTest.ComputerScience.VerificationCommandContracts
