/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.CircularSecurity

/-!
# Tests for single-key circular security
-/

namespace Cslib.Crypto.Framework.CircularSecurity

variable (length : ℕ → ℕ) (PK SK C R : ℕ → Type) [∀ n, Nonempty (R n)]
  (Sch : (n : ℕ) → PKEScheme (Fin (length n) → Bool) (PK n) (SK n) (C n))
  (encode : (n : ℕ) → SK n → Fin (length n) → Bool)
  (hencode : ∀ n, Function.Injective (encode n))
  (CircularAdmissible : ((n : ℕ) → CircularAdversary (PK n) (C n) (R n)) → Prop)
  (hCircular : ∃ A, CircularAdmissible A)

/-- The default checks only distinguishing security. -/
example : (singleKeyCircularSecurity length PK SK C R Sch encode hencode
    CircularAdmissible hCircular).val ↔
    AsymptoticallySecure
      (fun n A => advantage (circularExp (Sch n) (encode n) A true)
        (circularExp (Sch n) (encode n) A false)) CircularAdmissible := by
  simp [singleKeyCircularSecurity]

/-- Supplying a class also checks CPA security with the auxiliary ciphertext. -/
example (CPAAdmissible :
    ((n : ℕ) → PubCPAAdversary (Fin (length n) → Bool) (PK n × C n) (C n) (R n)) → Prop)
    (hCPA : ∃ A, CPAAdmissible A) :
    (singleKeyCircularSecurity length PK SK C R Sch encode hencode CircularAdmissible hCircular
      (some ⟨CPAAdmissible, hCPA⟩)).val ↔
    AsymptoticallySecure
      (fun n A => advantage (circularExp (Sch n) (encode n) A true)
        (circularExp (Sch n) (encode n) A false)) CircularAdmissible ∧
    AsymptoticallySecure (fun n A => guessAdvantage
      (pubCpaGame (withEncryptedSecretKey (Sch n) (encode n)) A)) CPAAdmissible := by
  simp [singleKeyCircularSecurity]

end Cslib.Crypto.Framework.CircularSecurity
