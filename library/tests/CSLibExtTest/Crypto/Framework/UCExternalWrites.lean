/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.UCExternalWrites

/-! Tests for external writes in UC: forced writes create missing instances, non-forced writes
reach the earliest created match or fail back to the initial instance, disclosure decides whether
the recipient learns the sender, a control function can forbid or redirect a write, and the
disclosure rule of the security experiment. Every request is sent by the active instance to
another instance. -/

namespace CSLibExtTest.Crypto.Framework.UCExternalWrites

open Cslib.Crypto.Framework.UCExternalWrites

/-- The environment, with code `0` and identifier `none`. -/
def env : ExtendedIdentity ℕ ℕ ℕ := ⟨0, none⟩

/-- An instance of code `1` for party `1` in session `7`, the sender in the tests. -/
def alice : ExtendedIdentity ℕ ℕ ℕ := ⟨1, some (1, 7)⟩

/-- An instance of code `3` for party `2` in session `7`. -/
def bob : ExtendedIdentity ℕ ℕ ℕ := ⟨3, some (2, 7)⟩

/-- An instance of code `3` for party `4` in session `7`, created after `bob`. -/
def dave : ExtendedIdentity ℕ ℕ ℕ := ⟨3, some (4, 7)⟩

/-- An instance of code `2` for party `3` in session `7`, not yet created. -/
def carol : ExtendedIdentity ℕ ℕ ℕ := ⟨2, some (3, 7)⟩

/-- A run in which the environment, `alice`, `bob` and `dave` were created in that order, every
tape is empty, `alice` is active and the environment is the initial instance. -/
def start : Configuration ℕ ℕ ℕ ℕ where
  instances := [env, alice, bob, dave]
  nodup := by decide
  contents _ _ := []
  contents_eq_nil _ _ _ := rfl
  active := alice
  active_mem := by decide
  initial := env
  initial_mem := by decide

/-- A write of the message `5` to the input tape, addressed as `a`, disclosing the sender's
extended identity when `d` is `true`. -/
def req (d : Bool) (a : Addressing ℕ ℕ ℕ) : WriteRequest ℕ ℕ ℕ ℕ :=
  ⟨d, a, .input, 5⟩

/-- A forced write to a missing instance creates it as the latest instance and activates it. -/
example : (start.externalWrite (req true (.forced carol))).instances =
    [env, alice, bob, dave, carol] := by decide

example : (start.externalWrite (req true (.forced carol))).active = carol := rfl

/-- The created instance receives the message, with the disclosed sender `alice`. -/
example : (start.externalWrite (req true (.forced carol))).contents carol .input =
    [(some alice, 5)] := by decide

/-- The created instance's other tapes start empty. -/
example : (start.externalWrite (req true (.forced carol))).contents carol .backdoor = [] := by
  decide

/-- A forced write to an existing instance creates nothing. -/
example : (start.externalWrite (req true (.forced bob))).instances = [env, alice, bob, dave] := by
  decide

/-- A non-forced write reaches the earliest created instance satisfying its predicate: of the two
instances running code `3`, `bob` was created before `dave`. -/
example : (start.externalWrite (req true (.nonForced fun e => e.code == 3))).active = bob := by
  decide

/-- Without disclosure, the recipient's tape records no sender. -/
example : (start.externalWrite (req false (.nonForced fun e => e.code == 3))).contents bob
    .input = [(none, 5)] := by decide

/-- Other tapes are untouched. -/
example : (start.externalWrite (req true (.forced bob))).contents bob .backdoor = [] := by
  decide

/-- A non-forced write that no existing instance satisfies fails: control returns to the initial
instance, and no instance is created. -/
example : (start.externalWrite (req true (.nonForced fun e => e.code == 2))).active = env := by
  decide

example : (start.externalWrite (req true (.nonForced fun e => e.code == 2))).instances =
    [env, alice, bob, dave] := by decide

/-- A control function that forbids every request gives no next configuration. -/
example : start.controlledWrite (fun _ _ => none) (req true (.forced carol)) = none := rfl

/-- A control function that redirects every request to `bob`. -/
example : ((start.controlledWrite (fun _ r => some { r with addressing := .forced bob })
    (req true (.forced carol))).map Configuration.active) = some bob := rfl

/-- A control function that forbids the requests of `alice` only. -/
example : start.controlledWrite (fun s r => if s = alice then none else some r)
    (req true (.forced carol)) = none := by decide

/-- With `bob` as the adversary, an undisclosed write by `bob` follows the disclosure rule, and an
undisclosed write by `alice`, a protocol instance, does not. -/
example : IsUCDisclosure bob bob (req false (.forced env)) := by
  unfold IsUCDisclosure; decide

example : ¬ IsUCDisclosure bob alice (req false (.forced bob)) := by
  unfold IsUCDisclosure; decide

/-- The environment may send either way. -/
example : IsUCDisclosure bob env (req false (.forced alice)) := by
  unfold IsUCDisclosure; decide

end CSLibExtTest.Crypto.Framework.UCExternalWrites
