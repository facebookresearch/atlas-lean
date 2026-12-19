/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Games
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Framework (PKEScheme winProb)
open Cslib.Probability.PMF (uniformOfFintype)
open scoped NNReal

/-- Sample an honest key pair, a uniform message, its encryption, and the adversary's guess.
The adversary receives only the public key and ciphertext; an absent guess loses. -/
noncomputable def oneWayRecoveryGame {M PK SK C : Type*}
    [Fintype M] [Nonempty M] [DecidableEq M]
    (S : PKEScheme M PK SK C) (A : PK → C → PMF (Option M)) : PMF Bool :=
  S.gen.bind fun kp => (uniformOfFintype M).bind fun m =>
    (S.enc kp.1 m).bind fun c => (A kp.1 c).map fun guess => decide (guess = some m)

/-- **One-wayness, unpredictability and spreadness of public-key encryption.**
The definition package consists of
one-wayness of a scheme family, concrete ε-unpredictability and γ-spreadness at each security
parameter, and strong unpredictability of the family, with the exact specifications below.

One-wayness requires negligible sampled-message recovery probability for every randomized
adversary family in `Efficient`. The caller supplies the intended class of probabilistic
polynomial-time algorithms; a query bound alone does not express this restriction. Finite,
nonempty message spaces permit uniform sampling, and decidable equality tests recovery.
No decryption correctness is needed to define the experiment. Fujisaki–Okamoto's decryption
comparison agrees with sampled-message recovery on correctly decrypted challenges.

Negligible bounds are nonnegative real functions with Mathlib's superpolynomial decay at the
natural security parameter. An individual bound may depend on the whole adversary family.
Ordinary unpredictability bounds every non-error ciphertext mass for each honest key pair and
message; γ-spreadness is precisely that bound at the real threshold `2 ^ (-γ)`.
Encryption errors are represented by `none` and are excluded from both unpredictability bounds.
Strong unpredictability has one negligible bound for all parameters, all public keys (including
malformed or adversarial keys), messages and `some c`. These masses are unconditional; decryption
rejection does not exclude a ciphertext.

Sources: E. Fujisaki and T. Okamoto, *Secure Integration of Asymmetric and Symmetric Encryption
Schemes*, Journal of Cryptology 26(1), 2013, Definitions 5.1–5.2; D. Hofheinz, K. Hövelmanns and
E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto Transformation*, TCC 2017, Section 2.1;
D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Attack Game 12.6, Definition 12.5, and Section 21.4.1. -/
def_wanted oneWayAndUnpredictability {M PK SK C : ℕ → Type*}
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, DecidableEq (M n)]
    (S : (n : ℕ) → PKEScheme (M n) (PK n) (SK n) (Option (C n)))
    (Efficient : ((n : ℕ) → PK n → Option (C n) → PMF (Option (M n))) → Prop) :
    Σ' (oneWay : Prop) (unpredictable gammaSpread : ℕ → ℝ → Prop)
      (stronglyUnpredictable : Prop),
      (oneWay ↔ ∀ A, Efficient A → ∃ ε : ℕ → ℝ≥0,
        Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ≥0)) ε ∧
        ∀ n, winProb (oneWayRecoveryGame (S n) (A n)) ≤ (ε n : ℝ)) ∧
      (∀ n ε, unpredictable n ε ↔
        ∀ kp ∈ (S n).gen.support, ∀ m (c : C n),
          ((S n).enc kp.1 m (some c)).toReal ≤ ε) ∧
      (∀ n γ, gammaSpread n γ ↔ unpredictable n ((2 : ℝ) ^ (-γ))) ∧
      (stronglyUnpredictable ↔ ∃ ε : ℕ → ℝ≥0,
        Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ≥0)) ε ∧
        ∀ n pk m c, ((S n).enc pk m (some c)).toReal ≤ (ε n : ℝ))

end Cslib.Crypto.PublicKey

end
