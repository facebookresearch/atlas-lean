/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.FunctionalEncryption

/-!
# Tests for the functional-encryption semantic-security experiment

A scheme that encrypts in the clear, with no master keys and empty functional keys, and the
adversary that asks no key query, challenges with `(false, true)` and outputs whether the
ciphertext is `true`. For the constant functionality, which reveals nothing, the challenge pair is
valid and the experiment outputs the challenge bit. For the identity functionality, the null
identifier already distinguishes the two messages, so the experiment aborts with `false` for both
challenge bits.
-/

namespace Cslib.Crypto.FunctionalEncryption.FunctionalEncryptionTests

open Framework

/-- Encryption in the clear: no master keys, empty functional keys, and the ciphertext is the
message, decrypted by applying the functionality. -/
noncomputable def clearScheme (F : Unit × Bool → Bool) :
    Scheme Unit Bool Bool Unit Unit Unit Bool F where
  setup := PMF.pure ((), ())
  keygen _ _ := PMF.pure ()
  enc _ m := PMF.pure m
  dec _ c := F ((), c)
  correct := by
    intro kp _ κ sk _ m c hc
    rw [PMF.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    rfl

/-- The adversary that asks no key query, challenges with `(false, true)` and outputs whether the
ciphertext is `true`. -/
noncomputable def readCiphertext : Adversary Unit Bool Unit Unit Bool Unit where
  coins := PMF.pure ()
  run _ _ _ := .pure ((false, true), fun c => .pure c)

/-- For the constant functionality, the experiment outputs the challenge bit. -/
example (b : Bool) :
    (semanticSecurityExperiment (fun _ => false) () (clearScheme fun _ => false)
      readCiphertext).1 b = PMF.pure b := by
  rw [(semanticSecurityExperiment _ _ _ _).2 b]
  cases b <;> simp [clearScheme, readCiphertext, PMF.pure_bind, PMF.pure_map, pick, Valid]

/-- For the identity functionality, the challenge pair differs under the null identifier, so the
experiment outputs `false` for both challenge bits. -/
example (b : Bool) :
    (semanticSecurityExperiment (fun p => p.2) () (clearScheme fun p => p.2)
      readCiphertext).1 b = PMF.pure false := by
  rw [(semanticSecurityExperiment _ _ _ _).2 b]
  cases b <;> simp [clearScheme, readCiphertext, PMF.pure_bind, PMF.pure_map, pick, Valid]

end Cslib.Crypto.FunctionalEncryption.FunctionalEncryptionTests
