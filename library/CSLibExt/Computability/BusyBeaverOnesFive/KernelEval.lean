/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
public meta import Lean

/-!
# Numbers computed by the kernel during elaboration

The machines that wait after the first levels of the search are needed as a literal in later
statements. The literal is computed while the file is elaborated, by letting the kernel reduce a
term, so that the source holds only this term. The kernel checks every statement about it again.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

-- This is only a marker for the meta code below; it never enters a statement or a proof term.
/-- A function that the kernel does not reduce; a computation ends with `found n` to hand over the
number `n`. -/
opaque found : ℕ → Bool

open Lean Meta Elab Term in
/-- `kernel_nat% t` lets the kernel reduce the Boolean term `t` to `found n` and is the number
`n`. -/
elab "kernel_nat% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``Bool)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  match Kernel.whnf (← getEnv) {} e with
  | .error ex => throwError "kernel_nat%: {ex.toMessageData {}}"
  | .ok v =>
    let a : Option Expr := v.getAppArgs[0]?
    match a with
    | some (Expr.lit (Literal.natVal n)) =>
      if v.isAppOfArity ``found 1 then return mkNatLit n
      else throwError "kernel_nat%: the term reduces to {v.getAppFn}"
    | _ => throwError "kernel_nat%: the term reduces to {v.getAppFn}"

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
