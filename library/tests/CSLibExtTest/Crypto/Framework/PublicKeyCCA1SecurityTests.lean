/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.PublicKeyCCA1Security

/-!
# Tests for the single-challenge CCA1 transcript rounds
-/

@[expose] public section

namespace Cslib.Crypto.Framework.PublicKeyCCA1SecurityTests

open Cslib.Crypto.Framework

/-- A query longer than the cap stops the rounds without asking the oracle. -/
example (input : CCA1Input) :
    cca1Rounds 1 0 (fun _ => (true, [true])) input 3 = .pure input := by
  simp [cca1Rounds]

/-- A halting request returns the state unchanged, transcript included. -/
example (input : CCA1Input) :
    cca1Rounds 1 5 (fun _ => (false, [])) input 3 = .pure input := by
  simp [cca1Rounds]

/-- With no fuel left, nothing is asked. -/
example (next : CCA1Input → Bool × List Bool) (input : CCA1Input) :
    cca1Rounds 1 5 next input 0 = .pure input := rfl

/-- The second stage starts from the first stage's state: the query made before the challenge,
with its answer, is in the transcript that the final guess reads. -/
example (pk : List Bool) (coins : Fin ((Polynomial.C 1 : Polynomial ℕ).eval 0) → Bool)
    (challenge : List Bool) :
    let A := cca1Adversary 0 (Polynomial.C 1) (fun _ => (true, [true])) (fun _ => ([], []))
      (fun _ => (false, [])) (fun s => decide (s.2.2.2.2 = [([true], [false])])) 0
    OracleComp.run (fun _ => none)
      ((OracleComp.run (fun _ => none) (A.run pk coins)).2 challenge) = true := by
  simp [cca1Adversary, cca1Rounds]
  rfl

end Cslib.Crypto.Framework.PublicKeyCCA1SecurityTests
