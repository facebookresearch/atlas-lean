/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.PublicKey.FunctionalEncryptionInjectiveNull

/-!
# Tests for functional encryption with an injective null function

The scheme that encrypts in the clear, for the identity functionality on bits, has advantage `0`
against every adversary. The public-key scheme whose ciphertext is the message, with the length
map `List.length`, is correct as functional encryption; with the zero length map it is not.
-/

namespace Cslib.Crypto.FunctionalEncryption.FunctionalEncryptionInjectiveNullTests

open Framework

/-- Encryption in the clear for a functionality on bits: no master keys, empty functional keys,
and the ciphertext is the message, decrypted by applying the functionality. -/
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

-- For the identity functionality, whose null function is injective, the scheme that publishes
-- the message has advantage `0` against every adversary.
example {R : Type} (A : Adversary Unit Bool Unit Unit Bool R) :
    advantage ((semanticSecurityExperiment (fun p => p.2) () (clearScheme fun p => p.2) A).1 false)
      ((semanticSecurityExperiment (fun p => p.2) () (clearScheme fun p => p.2) A).1 true) = 0 :=
  advantage_semanticSecurityExperiment_eq_zero _ _ (fun _ _ h => h) _ _

/-- The public-key scheme whose ciphertext is the message and whose decryption returns it. -/
noncomputable def plainPKE : PKEScheme (List Bool) Unit Unit (List Bool) where
  gen := PMF.pure ((), ())
  enc _ m := PMF.pure m
  dec _ c := some c

-- With the length map `List.length`, the view as functional encryption is correct.
example : ∀ kp ∈ plainPKE.gen.support, ∀ κ, ∀ sk ∈ (ofPKEKeygen kp.2 κ).support, ∀ m,
    ∀ c ∈ (plainPKE.enc kp.1 m).support,
      ofPKEDec plainPKE List.length sk c = ofPKEFunctionality (κ, m) := by
  refine (ofPKE_correct_iff plainPKE List.length).2 ⟨?_, ?_⟩
  · intro kp _ m c hc
    simp only [plainPKE, PMF.support_pure, Set.mem_singleton_iff] at hc
    simp [plainPKE, hc]
  · intro kp _ m c hc
    simp only [plainPKE, PMF.support_pure, Set.mem_singleton_iff] at hc
    simp [hc]

-- With the zero length map it is not: the message `[true]` has length `1`.
example : ¬∀ kp ∈ plainPKE.gen.support, ∀ κ, ∀ sk ∈ (ofPKEKeygen kp.2 κ).support, ∀ m,
    ∀ c ∈ (plainPKE.enc kp.1 m).support,
      ofPKEDec plainPKE (fun _ => 0) sk c = ofPKEFunctionality (κ, m) := by
  rw [ofPKE_correct_iff]
  rintro ⟨-, h⟩
  have := h ((), ()) (by simp [plainPKE]) [true] [true] (by simp [plainPKE])
  simp at this

end Cslib.Crypto.FunctionalEncryption.FunctionalEncryptionInjectiveNullTests
