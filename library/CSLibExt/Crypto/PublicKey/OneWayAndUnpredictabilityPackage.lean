/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.OneWayAndUnpredictability
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
import CSLibExt.Crypto.Framework.Negligible

/-!
# One-wayness, unpredictability and spreadness as one definition package

`oneWayAndUnpredictability` collects four notions for a family of public-key encryption schemes
whose encryption may output the error `none`: one-wayness, concrete `ε`-unpredictability and
`γ`-spreadness at each security parameter, and strong unpredictability. Its negligibility
conditions ask for a nonnegative real bound with Mathlib's superpolynomial decay at the natural
security parameter. `oneWayRecoveryGame` is the one-wayness experiment for a single scheme.

* Its one-wayness is `IsOneWay` and its strong unpredictability is `IsStronglyUnpredictable`.
  Both state negligibility as `Framework.NegligibleAdv`, a bound by a negligible rational
  function; `isOneWay_iff_exists_superpolynomialDecay` and
  `isStronglyUnpredictable_iff_exists_superpolynomialDecay` restate them with the package's
  nonnegative bounds of superpolynomial decay.
* Its `ε`-unpredictability bounds by `ε`, for each key pair in the support of key generation and
  each message, the probability of each non-error ciphertext `some c`, and its `γ`-spreadness is
  that bound at `ε = 2 ^ (-γ)`. `IsUnpredictable` bounds the probability of the error `none` as
  well: `isUnpredictable_option_iff` shows that it is the package's bound together with the same
  bound on the error.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Filter
open Framework (NegligibleAdv PKEScheme winProb)
open Cslib.Probability.PMF (uniformOfFintype)
open scoped NNReal

/-- Sample an honest key pair, a uniform message, its encryption, and the adversary's guess.
The adversary receives only the public key and ciphertext; an absent guess loses. -/
noncomputable def oneWayRecoveryGame {M PK SK C : Type*}
    [Fintype M] [Nonempty M] [DecidableEq M]
    (S : PKEScheme M PK SK C) (A : PK → C → PMF (Option M)) : PMF Bool :=
  S.gen.bind fun kp => (uniformOfFintype M).bind fun m =>
    (S.enc kp.1 m).bind fun c => (A kp.1 c).map fun guess => decide (guess = some m)

/- Superpolynomial decay of a nonnegative function is the same in `ℝ≥0` and in `ℝ`. -/
private theorem superpolynomialDecay_coe_iff {ε : ℕ → ℝ≥0} :
    Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ≥0)) ε ↔
      Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ)) fun n => (ε n : ℝ) := by
  refine forall_congr' fun z => ?_
  rw [← NNReal.tendsto_coe, NNReal.coe_zero]
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]

/- A real function is a negligible advantage exactly when a nonnegative function of
superpolynomial decay bounds it. -/
private theorem negligibleAdv_iff_exists_nnreal {f : ℕ → ℝ} :
    NegligibleAdv f ↔ ∃ ε : ℕ → ℝ≥0,
      Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ≥0)) ε ∧ ∀ n, f n ≤ ε n := by
  constructor
  · rintro ⟨e, he, hle⟩
    have hg : NegligibleAdv fun n => max (e n : ℝ) 0 := by
      refine NegligibleAdv.of_eventually_le fun c => ?_
      obtain ⟨N, hN⟩ := (show NegligibleAdv fun n => (e n : ℝ) from
        ⟨e, he, fun _ => le_rfl⟩).eventually_le c
      exact ⟨N, fun n hn => max_le (hN n hn) (by positivity)⟩
    refine ⟨fun n => (e n : ℝ).toNNReal, superpolynomialDecay_coe_iff.2 ?_,
      fun n => (hle n).trans (Real.le_coe_toNNReal _)⟩
    simpa only [Real.coe_toNNReal'] using
      hg.superpolynomialDecay (Eventually.of_forall fun _ => le_max_right _ _)
  · rintro ⟨ε, hε, hle⟩
    exact (NegligibleAdv.of_superpolynomialDecay (superpolynomialDecay_coe_iff.1 hε)).mono hle

/- One-wayness with negligibility read as a bound by a nonnegative function of superpolynomial
decay, at the experiment `oneWayRecoveryGame`. -/
theorem isOneWay_iff_exists_superpolynomialDecay {M PK SK C : ℕ → Type*}
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, DecidableEq (M n)]
    (S : (n : ℕ) → PKEScheme (M n) (PK n) (SK n) (C n))
    (Admissible : ((n : ℕ) → PK n → C n → PMF (Option (M n))) → Prop) :
    IsOneWay S Admissible ↔ ∀ A, Admissible A → ∃ ε : ℕ → ℝ≥0,
      Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ≥0)) ε ∧
        ∀ n, winProb (oneWayRecoveryGame (S n) (A n)) ≤ (ε n : ℝ) :=
  forall₂_congr fun _ _ => negligibleAdv_iff_exists_nnreal

/- Strong unpredictability with negligibility read as a bound by a nonnegative function of
superpolynomial decay. -/
theorem isStronglyUnpredictable_iff_exists_superpolynomialDecay {M PK SK C : ℕ → Type*}
    (S : (n : ℕ) → PKEScheme (M n) (PK n) (SK n) (Option (C n))) :
    IsStronglyUnpredictable S ↔ ∃ ε : ℕ → ℝ≥0,
      Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ≥0)) ε ∧
        ∀ n pk m c, ((S n).enc pk m (some c)).toReal ≤ (ε n : ℝ) := by
  constructor
  · rintro ⟨ε, hε, h⟩
    obtain ⟨ε', hε', hle⟩ := negligibleAdv_iff_exists_nnreal.1 hε
    exact ⟨ε', hε', fun n pk m c => (h n pk m c).trans (hle n)⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨fun n => ε n, negligibleAdv_iff_exists_nnreal.2 ⟨ε, hε, fun _ => le_rfl⟩, h⟩

/- For ciphertexts with an error value `none`, `ε`-unpredictability bounds the probability of
each non-error ciphertext `some c` and the probability of the error. -/
theorem isUnpredictable_option_iff {M PK SK C : Type*} (S : PKEScheme M PK SK (Option C))
    (ε : ℝ) :
    IsUnpredictable S ε ↔
      (∀ kp ∈ S.gen.support, ∀ m (c : C), (S.enc kp.1 m (some c)).toReal ≤ ε) ∧
        ∀ kp ∈ S.gen.support, ∀ m, (S.enc kp.1 m none).toReal ≤ ε := by
  constructor
  · intro h
    exact ⟨fun kp hkp m c => h kp hkp m (some c), fun kp hkp m => h kp hkp m none⟩
  · rintro ⟨hsome, hnone⟩ kp hkp m (_ | c)
    · exact hnone kp hkp m
    · exact hsome kp hkp m c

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
def oneWayAndUnpredictability {M PK SK C : ℕ → Type*}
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
        ∀ n pk m c, ((S n).enc pk m (some c)).toReal ≤ (ε n : ℝ)) :=
  ⟨IsOneWay S Efficient,
    fun n ε => ∀ kp ∈ (S n).gen.support, ∀ m (c : C n), ((S n).enc kp.1 m (some c)).toReal ≤ ε,
    fun n γ => ∀ kp ∈ (S n).gen.support, ∀ m (c : C n),
      ((S n).enc kp.1 m (some c)).toReal ≤ (2 : ℝ) ^ (-γ),
    IsStronglyUnpredictable S, isOneWay_iff_exists_superpolynomialDecay S Efficient,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    isStronglyUnpredictable_iff_exists_superpolynomialDecay S⟩

end Cslib.Crypto.PublicKey

end
