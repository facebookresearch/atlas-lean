/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.VerificationCommandExecutions

/-!
# Verification commands for procedure contracts

`procedureContractChecks` gives the caller's command and the callee's safety obligation for
one integer value parameter and one integer result. `Command.DoesNotWrite` excludes both
assignments and havoc to the callee's parameter, including inside sequences and choices.
-/

@[expose] public section

namespace Cslib.ProgramLogic.VerificationCommands

-- No assignment or havoc in the command targets `x`.
@[nolint docBlame]
def Command.DoesNotWrite {L : FirstOrder.Language} {Var : Type*} (x : Var) :
    Command L Var → Prop
  | .assign y _ | .havoc y => y ≠ x
  | .assert _ | .assume _ => True
  | .seq c d | .choice c d => c.DoesNotWrite x ∧ d.DoesNotWrite x

/-- **Checking a procedure call against its contract.** Use separate integer stores for the
caller and the callee, without globals or heap. The precondition `P` has one free-variable
slot for the value parameter `x`; the postcondition `Q` has two slots, `false` for `x` and
`true` for the result `r`. The callee's `body` must have no assignment or havoc targeting `x`.
The language is interpreted on the integers, so the argument term `e` is total and has no
side effects. Decidable equality on callee variables is used for store updates in the body check.

The first component, for the call with argument `e` and destination `y`, is
`z := e; assert P(z); havoc y; assume Q(z, y)`. Original caller variables are embedded by
`some`, so `z = none` is absent from the original program and assertions. Neither contract
formula mentions a caller variable before relabelling. The command models the contract's
allowed results, not the body's exact input/output behaviour.

The second component is the obligation that `assume P(x); body; assert Q(x, r)` has no
failing execution from any initial callee store. It does not require a successful execution.

Source: Peter Müller, *Building Deductive Program Verifiers*, §2.2, “Procedures”
(not read; unverified). -/
def procedureContractChecks {L : FirstOrder.Language} {Caller Callee : Type*}
    [L.Structure ℤ] [DecidableEq Callee]
    (P : L.Formula Unit) (Q : L.Formula Bool) (x r : Callee) (body : Command L Callee)
    (_hbody : body.DoesNotWrite x) (y : Caller) (e : L.Term Caller) :
    Command L (Option Caller) × Prop :=
  let call := Command.seq (.assign none (e.relabel some))
    (.seq (.assert (P.relabel fun _ => none))
      (.seq (.havoc (some y)) (.assume (Q.relabel fun b => if b then some y else none))))
  let check := Command.seq (.assume (P.relabel fun _ => x))
    (.seq body (.assert (Q.relabel fun b => if b then r else x)))
  (call, ∀ s, (executionSemantics L Callee).safe check s)

end Cslib.ProgramLogic.VerificationCommands
