/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay

/-!
# Authenticated encryption

A security predicate combining CPA confidentiality and ciphertext integrity, with a one-time
refinement.

## Main definitions

* `Cslib.Crypto.Framework.authenticatedEncryption`: the security predicate, with its defining
  condition, for a family of symmetric ciphers and given classes of efficient adversaries.

## Implementation notes

The definition keeps the namespace `Cslib.Crypto.Framework` and the universe variables of the
wanted module, so its full name matches the wanted statement's page. Its value is the defining
condition itself.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
-/

@[expose] public section

namespace Cslib.Crypto.Framework

universe u v w r

/-- **Authenticated encryption.** A symmetric cipher family provides authenticated encryption
exactly when every efficient chosen-plaintext adversary has negligible CPA advantage and every
efficient ciphertext forger has negligible probability of producing a fresh, valid ciphertext.
The predicates `EfficientCPA` and `EfficientCtxt` specify the intended efficient oracle-algorithm
families, including their coin spaces; query bounds alone do not impose polynomial running time.
Negligibility is superpolynomial decay in the security parameter along `Filter.atTop`.

`Secure false` is ordinary authenticated encryption; `Secure true` is its one-time refinement.
One-time security counts the challenge as the single encryption in the CPA game, so both ordinary
oracle stages together have query bound zero. The integrity game permits at most one encryption
oracle query. Its existing `ctxtGame` checks that the forged ciphertext was never an oracle answer
and that decryption returns a message rather than `none`. Message types represent fixed-length
messages, as in the prerequisite CPA game.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023;
M. Bellare and C. Namprempre, *Authenticated Encryption: Relations among Notions and Analysis of
the Generic Composition Paradigm*, ASIACRYPT 2000, LNCS 1976. -/
def authenticatedEncryption
    (M : ℕ → Type u) (K : ℕ → Type v) (C : ℕ → Type w) [∀ n, DecidableEq (C n)]
    (S : (n : ℕ) → SymmEncScheme (M n) (K n) (C n))
    (EfficientCPA : (R : ℕ → Type r) →
      ((n : ℕ) → CPAAdversary (M n) (C n) (R n)) → Prop)
    (EfficientCtxt : (R : ℕ → Type r) →
      ((n : ℕ) → CtxtForger (M n) (C n) (R n)) → Prop) :
    {Secure : Bool → Prop // ∀ oneTime : Bool, Secure oneTime ↔
      ((∀ (R : ℕ → Type r) (A : (n : ℕ) → CPAAdversary (M n) (C n) (R n)),
          EfficientCPA R A →
          (oneTime = true → ∀ n : ℕ, (A n).QueryBounded 0) →
          Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
            (fun n : ℕ => cpaAdvantage (S n) (A n))) ∧
        (∀ (R : ℕ → Type r) (A : (n : ℕ) → CtxtForger (M n) (C n) (R n)),
          EfficientCtxt R A →
          (oneTime = true → ∀ n : ℕ, (A n).QueryBounded 1) →
          Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
            (fun n : ℕ => ctxtAdvantage (S n) (A n))))} :=
  ⟨fun oneTime =>
    (∀ (R : ℕ → Type r) (A : (n : ℕ) → CPAAdversary (M n) (C n) (R n)),
        EfficientCPA R A →
        (oneTime = true → ∀ n : ℕ, (A n).QueryBounded 0) →
        Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
          (fun n : ℕ => cpaAdvantage (S n) (A n))) ∧
      (∀ (R : ℕ → Type r) (A : (n : ℕ) → CtxtForger (M n) (C n) (R n)),
        EfficientCtxt R A →
        (oneTime = true → ∀ n : ℕ, (A n).QueryBounded 1) →
        Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
          (fun n : ℕ => ctxtAdvantage (S n) (A n))),
    fun _ => Iff.rfl⟩

end Cslib.Crypto.Framework
