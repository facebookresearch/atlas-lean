/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic

/-!
# Single-key circular security

A distinguishing experiment for fixed-length encodings of secret keys and a security
predicate with an optional chosen-plaintext challenge.
-/

@[expose] public section

namespace Cslib.Crypto.Framework.CircularSecurity

/-- A randomized test of a public key and one ciphertext. -/
structure CircularAdversary (PK C R : Type*) where
  coins : PMF R
  guess : PK → C → R → Bool

/-- The single-key circular experiment; `true` encrypts the encoded secret key and `false`
encrypts an all-zero message of the same fixed length. -/
noncomputable def circularExp {ℓ : ℕ} {PK SK C R : Type*}
    (S : PKEScheme (Fin ℓ → Bool) PK SK C) (encode : SK → Fin ℓ → Bool)
    (A : CircularAdversary PK C R) (b : Bool) : PMF Bool :=
  S.gen.bind fun kp => A.coins.bind fun r =>
    (S.enc kp.1 (if b then encode kp.2 else fun _ => false)).map fun c =>
      A.guess kp.1 c r

/-- Supply an encryption of the supplied encoding of the paired secret key as public auxiliary
input to `pubCpaGame`.
The ordinary challenge still uses the original encryption algorithm and public key. -/
noncomputable def withEncryptedSecretKey {ℓ : ℕ} {PK SK C : Type*}
    (S : PKEScheme (Fin ℓ → Bool) PK SK C) (encode : SK → Fin ℓ → Bool) :
    PKEScheme (Fin ℓ → Bool) (PK × C) SK C where
  gen := S.gen.bind fun kp =>
    (S.enc kp.1 (encode kp.2)).map fun c => ((kp.1, c), kp.2)
  enc pk m := S.enc pk.1 m
  dec := S.dec

-- The wanted signature requires proofs of injectivity and inhabitation; the predicate
-- depends on the encoding and the admissibility class, not on those proofs.
set_option linter.unusedVariables false in
/-- **Single-key circular security.** Specify a security predicate by negligible distinguishing
advantage between `(pk, E(pk, sk))` and `(pk, E(pk, 0^{|sk|}))` for every admissible adversary
family. The key pair comes from one key-generation draw, and each encryption uses the scheme's
probability distribution. The distinguishing normalization is the absolute difference of the
two acceptance probabilities (`advantage`).

This is the fixed-length instance: at parameter `n`, messages are `Fin (length n) → Bool`, and
`encode n` injectively represents secret keys in that space. Thus the zero message has precisely
the encoded secret key's length, and ordinary CPA challenge messages also have equal length.

With `CPAClass = some ⟨Admissible, h⟩`, additionally require CPA security for that class when the
adversary receives one encryption of the paired secret key before choosing its ordinary challenge
messages. This refinement uses `pubCpaGame` and its guessing normalization `|Pr[win] - 1/2|`;
`CPAClass = none` specifies only the ciphertext distinguishing definition.

For the computational interpretation, the caller supplies the intended efficient adversary
families (including their coin sampling) as `CircularAdmissible` and the optional CPA class,
relative to the chosen efficient encoding and scheme algorithms. Nonempty coin types and inhabited
admissible classes exclude vacuous security.

Sources: D. Boneh, S. Halevi, M. Hamburg and R. Ostrovsky, *Circular-Secure Encryption from
Decision Diffie-Hellman*, CRYPTO 2008, LNCS 5157; D. Boneh and V. Shoup, *A Graduate Course in
Applied Cryptography*, version 0.6, 2023. -/
def singleKeyCircularSecurity (length : ℕ → ℕ) (PK SK C R : ℕ → Type)
    [∀ n, Nonempty (R n)]
    (Sch : (n : ℕ) → PKEScheme (Fin (length n) → Bool) (PK n) (SK n) (C n))
    (encode : (n : ℕ) → SK n → Fin (length n) → Bool)
    (hencode : ∀ n, Function.Injective (encode n))
    (CircularAdmissible : ((n : ℕ) → CircularAdversary (PK n) (C n) (R n)) → Prop)
    (hCircular : ∃ A, CircularAdmissible A)
    (CPAClass : Option { Admissible :
      ((n : ℕ) → PubCPAAdversary (Fin (length n) → Bool) (PK n × C n) (C n) (R n)) → Prop //
      ∃ A, Admissible A } := none) :
    { Secure : Prop // Secure ↔
      AsymptoticallySecure
        (fun n A => advantage (circularExp (Sch n) (encode n) A true)
          (circularExp (Sch n) (encode n) A false)) CircularAdmissible ∧
      (∀ adm ∈ CPAClass, AsymptoticallySecure
        (fun n A => guessAdvantage
          (pubCpaGame (withEncryptedSecretKey (Sch n) (encode n)) A)) adm.val) } :=
  ⟨AsymptoticallySecure
      (fun n A => advantage (circularExp (Sch n) (encode n) A true)
        (circularExp (Sch n) (encode n) A false)) CircularAdmissible ∧
    (∀ adm ∈ CPAClass, AsymptoticallySecure
      (fun n A => guessAdvantage
        (pubCpaGame (withEncryptedSecretKey (Sch n) (encode n)) A)) adm.val),
    Iff.rfl⟩

end Cslib.Crypto.Framework.CircularSecurity

end
