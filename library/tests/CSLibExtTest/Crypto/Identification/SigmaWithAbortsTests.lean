/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.SigmaWithAborts

/-!
# Tests for Sigma protocols with aborts

**A toy protocol with aborts.** `toy` has one statement, one witness, and coins, commitments,
challenges and responses in `Bool`. The commitment is the coin `k`; the prover aborts when
`k && e` holds and otherwise answers `xor k e`; the verifier checks `z = xor a e`. It is complete up
to aborts, and it aborts on exactly one of the four runs. With a verifier that rejects everything
it is not complete up to aborts, since a non-aborting run exists. A prover that always aborts is
complete up to aborts whatever the verifier, and its accepted view is `PMF.pure none` for every
challenge: the commitments of aborted runs are erased.

**Schnorr never aborts.** Through `SigmaProtocol.toWithAborts`, the Schnorr Sigma protocol over
`ZMod 11` written multiplicatively is complete up to aborts and non-abort special honest-verifier
zero knowledge with the simulator `Schnorr.sigmaSimAt` wrapped in `some`.
-/

@[expose] public section

namespace Cslib.Crypto.SigmaWithAbortsTests

open Cslib.Crypto.Identification Cslib.Crypto.PublicKey

/-! ### A toy protocol with aborts -/

/-- A toy Sigma protocol with aborts: commit to the coin `k`, abort when `k && e`, otherwise
answer `xor k e`, and accept `z` when `z = xor a e`. -/
def toy : SigmaProtocolWithAborts Unit Unit Bool Bool Bool Bool where
  Rel _ _ := True
  commit _ _ k := k
  respond _ _ k e := if k && e then none else some (xor k e)
  verify _ a e z := z == xor a e

example : toy.CompleteUpToAborts := by
  intro x w _ k e z hz
  cases k <;> cases e <;> simp_all [toy]

/-- The toy prover aborts on the run with coin `true` and challenge `true`, and only there. -/
example : toy.respond () () true true = none ∧ toy.respond () () true false = some true ∧
    toy.respond () () false true = some true ∧ toy.respond () () false false = some false := by
  decide

/-- The toy prover with a verifier that rejects everything is not complete up to aborts. -/
example : ¬ ({ toy with verify := fun _ _ _ _ => false } :
    SigmaProtocolWithAborts Unit Unit Bool Bool Bool Bool).CompleteUpToAborts := by
  intro h
  exact absurd (h () () trivial false false false rfl) (by decide)

/-- A prover that always aborts. -/
def alwaysAbort (verify : Unit → Bool → Bool → Bool → Bool) :
    SigmaProtocolWithAborts Unit Unit Bool Bool Bool Bool where
  Rel _ _ := True
  commit _ _ k := k
  respond _ _ _ _ := none
  verify := verify

/-- A prover that always aborts is complete up to aborts, whatever the verifier. -/
example (verify : Unit → Bool → Bool → Bool → Bool) : (alwaysAbort verify).CompleteUpToAborts := by
  intro x w _ k e z hz
  cases hz

/-- The accepted view of a prover that always aborts is `none` with probability one: the
commitments of its aborted runs are erased. -/
example (verify : Unit → Bool → Bool → Bool → Bool) (e : Bool) :
    (alwaysAbort verify).acceptedView () () e = PMF.pure none := by
  rw [SigmaProtocolWithAborts.acceptedView]
  exact PMF.map_const _ _

/-- A prover that always aborts is non-abort special HVZK with the simulator that always outputs
`none`. -/
example (verify : Unit → Bool → Bool → Bool → Bool) :
    (alwaysAbort verify).NonAbortSpecialHVZK fun _ _ => PMF.pure none := by
  intro x w _ e
  rw [SigmaProtocolWithAborts.acceptedView]
  exact PMF.map_const _ _

/-! ### Schnorr as a Sigma protocol that never aborts -/

section Schnorr

/-- `ZMod 11`, written multiplicatively. -/
abbrev G11 := Multiplicative (ZMod 11)

/-- The generator. -/
abbrev g : G11 := Multiplicative.ofAdd 1

theorem g_pow : g ^ 11 = 1 := by decide

example : (Schnorr.sigma 11 g).toWithAborts.CompleteUpToAborts :=
  ((Schnorr.sigma 11 g).completeUpToAborts_toWithAborts_iff).2 (Schnorr.sigma_complete g_pow)

example : (Schnorr.sigma 11 g).toWithAborts.NonAbortSpecialHVZK
    (fun y r => (Schnorr.sigmaSimAt 11 g y r).map some) :=
  ((Schnorr.sigma 11 g).nonAbortSpecialHVZK_toWithAborts_iff _).2 (Schnorr.sigma_specialHVZK g_pow)

/-- The Schnorr prover never aborts. -/
example (y : {y : G11 // y ^ 11 = 1}) (x k r : ZMod 11) :
    (Schnorr.sigma 11 g).toWithAborts.respond y x k r ≠ none := by
  simp [SigmaProtocol.toWithAborts]

end Schnorr

end Cslib.Crypto.SigmaWithAbortsTests
