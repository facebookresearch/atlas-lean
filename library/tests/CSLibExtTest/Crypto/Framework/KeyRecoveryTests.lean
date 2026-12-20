/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.KeyRecovery

/-!
# Key-recovery experiment tests

An adversary that makes no query and outputs a fixed key meets every query budget, and with a single
key it recovers the key with success rate `1`.
-/

@[expose] public section

namespace Cslib.Crypto.KeyRecoveryTests

open Cslib.Crypto.Framework Cslib.Crypto.KeyRecovery

/-- An adversary that makes no query and outputs the key `k`. -/
def constantGuess {K X R : Type} (k : K) : R → OracleComp X X K := fun _ => .pure k

example {K X R : Type} (k : K) (q : ℕ) :
    IsKeyRecoveryQueryBounded (constantGuess (X := X) (R := R) k) q :=
  fun _ => FreeM.isQueryBounded_pure q k

example : keyRecoverySuccessRate (constantGuess (X := Bool) (R := Unit) ())
    (fun _ => 1) = 1 := by
  simp only [keyRecoverySuccessRate, keyRecoveryGame, constantGuess]
  simp [PMF.bind_const]
  change winProb (PMF.map (Function.const Unit true) _) = 1
  rw [PMF.map_const]
  simp

end Cslib.Crypto.KeyRecoveryTests
