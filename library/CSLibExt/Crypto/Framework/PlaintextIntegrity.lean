/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic

/-!
# Plaintext integrity for symmetric encryption

`ptxtGame` tests freshness of the decrypted message against the encryption queries.
`plaintextIntegrity` packages the resulting asymptotic predicate with its characterization.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- The plaintext-integrity experiment: sample a key and the forger's coins, run the forger
with the encryption oracle, and accept exactly when its ciphertext decrypts to a message
that was never an encryption query. Decryption failure loses. -/
noncomputable def ptxtGame {M K C R : Type*} [DecidableEq M]
    (S : SymmEncScheme M K C) (A : CtxtForger M C R) : PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r =>
    (OracleComp.evalLog (S.enc k) (A.forge r)).map fun p =>
      match S.dec k p.1 with
      | none => false
      | some m => decide (m ∉ p.2.map Prod.fst)

/-- **Plaintext integrity (INT-PTXT, fresh-message unforgeability).** The wanted predicate
on symmetric encryption scheme families holds exactly when every efficient adversary family
with an encryption oracle wins `ptxtGame` with negligible probability in the security parameter.
The adversary's ciphertext must decrypt successfully to a plaintext never submitted to the
oracle. New ciphertexts of previously queried plaintexts do not win; ciphertext integrity
(`ctxtGame`) also counts these when the ciphertext was never an oracle answer.

`Efficient` is the intended class of probabilistic polynomial-time oracle adversary families.
It is supplied explicitly, as in the asymptotic framework: polynomially many oracle queries
alone do not express polynomial running time. Quantification includes all adversary coin-type
families `R`; the key and coin distributions and fresh encryption randomness are those of the
existing scheme, forger and oracle evaluator.

Sources: M. Bellare and C. Namprempre, "Authenticated Encryption: Relations among Notions and
Analysis of the Generic Composition Paradigm", ASIACRYPT 2000, LNCS 1976 (2000);
J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed., CRC Press (2020). -/
def plaintextIntegrity {M K C : ℕ → Type} [∀ n, DecidableEq (M n)]
    (Efficient : (R : ℕ → Type) → ((n : ℕ) → CtxtForger (M n) (C n) (R n)) → Prop) :
    { Integrity : ((n : ℕ) → SymmEncScheme (M n) (K n) (C n)) → Prop //
      ∀ S, Integrity S ↔
        ∀ (R : ℕ → Type) (A : (n : ℕ) → CtxtForger (M n) (C n) (R n)),
          Efficient R A → NegligibleAdv (fun n => winProb (ptxtGame (S n) (A n))) } :=
  ⟨fun S => ∀ (R : ℕ → Type) (A : (n : ℕ) → CtxtForger (M n) (C n) (R n)),
    Efficient R A → NegligibleAdv (fun n => winProb (ptxtGame (S n) (A n))), fun _ => Iff.rfl⟩

end Cslib.Crypto.Framework

end
