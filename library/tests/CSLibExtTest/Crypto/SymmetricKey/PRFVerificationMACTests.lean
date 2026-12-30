/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.PRFVerificationMACBound

/-! # Replays, repeated verification, and exact query counts -/

namespace Cslib.Crypto.PRF.VerificationMAC

open Cslib.Crypto.Framework

private def stop : Forger Bool Bool := .pure ()

-- A known pair accepts as an answer but does not win. If the wrapper
-- incorrectly returned rejection, this tree would check a fresh pair.
private def replay : Forger Bool Bool := .liftBind (.inl false) fun tag =>
  .liftBind (.inr (false, tag)) fun ok =>
    if ok.down then stop else .liftBind (.inr (true, false)) fun _ => stop

example : run (fun _ => false) [] replay = false := by decide +kernel

-- A failed guess does not count as a signing query. A later correct guess
-- at the same message can win; the tag for that message has not changed.
private def twoGuesses : Forger Unit Bool :=
  .liftBind (.inr ((), false)) fun _ => .liftBind (.inr ((), true)) fun _ => .pure ()

private theorem twoGuesses_bounded : QueryBounded 0 2 twoGuesses := by
  refine ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩

private theorem twoGuesses_wins (O : Unit → Bool) : run O [] twoGuesses = true := by
  cases h : O () <;> simp [twoGuesses, run, h]

example : winProb (prfRand (fun _ : Unit => reduction [] twoGuesses)) = 1 := by
  rw [prfRand, winProb_map_uniform]
  simp [run_reduction, twoGuesses_wins]

private def sameGuessTwice : Forger Unit Bool :=
  .liftBind (.inr ((), false)) fun _ => .liftBind (.inr ((), false)) fun _ => .pure ()

example (O : Unit → Bool) : run O [] sameGuessTwice = true ↔ O () = false := by
  cases h : O () with
  | false => simp [sameGuessTwice, run, h]
  | true => simp [sameGuessTwice, run, h]; rfl

example : FreeM.IsQueryBounded 2 (reduction [] twoGuesses) :=
  reduction_bounded [] 0 2 _ twoGuesses_bounded

-- Exactly two calls when the first guess fails; no final oracle query is
-- needed to check a separate candidate after the verification sequence.
example : ((reduction [] twoGuesses).queries (fun _ => true)) = [(), ()] := by
  decide +kernel

-- Signing, even on two different messages, does not suffice to win.
private def signingOnly : Forger Bool Bool := .liftBind (.inl false) fun _ =>
  .liftBind (.inl true) fun _ => stop

example (O : Bool → Bool) : run O [] signingOnly = false := rfl

-- One-bit specialization: the two queried tags are the two possible
-- guesses, but the advantage term still appears only once.
private def bitGuesses : Forger (Fin 1 → Bool) (Fin 1 → Bool) :=
  .liftBind (.inr (fun _ => false, fun _ => false)) fun _ =>
    .liftBind (.inr (fun _ => false, fun _ => true)) fun _ => .pure ()

example (F : Unit → (Fin 1 → Bool) → Fin 1 → Bool) :
    ∃ D : Unit → OracleComp (Fin 1 → Bool) (Fin 1 → Bool) Bool,
      (∀ s, FreeM.IsQueryBounded 2 (D s)) ∧
      winProb (game F (fun _ : Unit => bitGuesses)) ≤ PRF.prfAdvantage F D + 1 := by
  simpa using bitGame_le F (fun _ : Unit => bitGuesses) 0 2
    (fun _ => ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩)

end Cslib.Crypto.PRF.VerificationMAC
