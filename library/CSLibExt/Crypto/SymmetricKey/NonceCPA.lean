/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic

/-!
# Nonce-based symmetric encryption and nonce CPA security

Encryption and decryption both take the nonce as an explicit input. In each left-or-right
experiment one key and one challenge bit are used for all adaptive encryption queries. Queries
carry a proof that the two messages have the same length; nonce freshness is a restriction on
adversaries, not a mechanism that aborts the oracle. It is checked on the supported transcripts
in both worlds.

The model allows arbitrary key and adversary coin distributions. Uniform key generation gives
Boneh and Shoup's experiment. As in `Framework.AsymptoticallySecure`, the intended class of
efficient adversary families is supplied by the caller, rather than identified with a polynomial
bound on the number of queries. The two-stage `Framework.cpaGame` is not used as an interpreter:
here every encryption query is a left-or-right query and there is no separate challenge.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  §5.5, pp. 201–202: syntax and correctness, Attack Game 5.3, and Definition 5.3.
  https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf
-/

@[expose] public section

namespace Cslib.Crypto.Modes

open Cslib.Crypto.Framework

/-- **Nonce-based symmetric encryption** (Boneh and Shoup, §5.5, pp. 201–202). A scheme on
messages `M`, keys `K`, nonces `N` and ciphertexts `C` has a key distribution `gen`, deterministic
encryption `enc k m n`, and deterministic decryption `dec k c n`, with `none` denoting failure.
The nonce is an external input to both algorithms. Correctness is a separate predicate. -/
structure NonceEncScheme (M K N C : Type*) where
  /-- The key-generation distribution. -/
  gen : PMF K
  /-- Deterministic encryption with the supplied nonce. -/
  enc : K → M → N → C
  /-- Deterministic decryption with the supplied nonce; `none` means failure. -/
  dec : K → C → N → Option M

variable {M K N C R : Type*}

/-- **Correctness of nonce-based encryption** (Boneh and Shoup, §5.5, p. 202). For every key in
the support of `gen`, every message and every nonce, decrypting the honest ciphertext with the
same nonce recovers the message. This is ordinary symmetric encryption correctness when the nonce
is carried in the input and in the ciphertext and encryption is a point mass. -/
def NonceEncScheme.Correct (S : NonceEncScheme M K N C) : Prop :=
  (SymmEncScheme.mk S.gen (fun (k : K) (p : M × N) => PMF.pure (S.enc k p.1 p.2, p.2))
    (fun k (p : C × N) => (S.dec k p.1 p.2).map (fun m => (m, p.2)))).Correct

/-- **Same-nonce round trip.** Correctness is equivalent to recovering every message encrypted
with a supported key when decryption is given the same nonce. -/
theorem NonceEncScheme.correct_iff (S : NonceEncScheme M K N C) : S.Correct ↔
    ∀ k ∈ S.gen.support, ∀ m n, S.dec k (S.enc k m n) n = some m := by
  constructor
  · intro h k hk m n
    have he := h k hk (m, n) (S.enc k m n, n) (by simp)
    change (S.dec k (S.enc k m n) n).map (fun m' => (m', n)) = some (m, n) at he
    cases hd : S.dec k (S.enc k m n) n with
    | none => simp [hd] at he
    | some value => simpa [hd] using he
  · intro h k hk p c hc
    rcases p with ⟨m, n⟩
    have hc' : c = (S.enc k m n, n) := by simpa using hc
    subst c
    simpa using congrArg (Option.map (fun m' : M => (m', n))) (h k hk m n)

/-- **Nonce CPA query** (Boneh and Shoup, Attack Game 5.3). The two messages have the same length
under the supplied length function. The adversary supplies the nonce. -/
structure NonceCPAQuery {M : Type*} (length : M → ℕ) (N : Type*) where
  /-- The message encrypted in the left world. -/
  left : M
  /-- The message encrypted in the right world. -/
  right : M
  /-- A query can only carry equal-length messages. -/
  length_eq : length left = length right
  /-- The nonce used in either world. -/
  nonce : N

/-- **Nonce CPA adversary** (Boneh and Shoup, Attack Game 5.3), before the freshness restriction.
Given sampled coins, it makes adaptive equal-length left-or-right queries, receives ciphertexts,
and outputs a bit. It may also output a bit without making a query. -/
structure NonceCPAAdversary {M : Type*} (length : M → ℕ) (N C R : Type*) where
  /-- The distribution of the adversary's coins. -/
  coins : PMF R
  /-- The adaptive oracle computation as a function of the adversary's coins. -/
  run : R → OracleComp (NonceCPAQuery length N) C Bool

variable {length : M → ℕ}

/-- **Nonce CPA experiment with its nonce transcript** (Boneh and Shoup, Attack Game 5.3).
Sample a key and independent adversary coins once. With `b` fixed for the entire run, reply to
every query with the encryption of the selected message (`false` for left, `true` for right)
under the supplied nonce. Return the guess and the list of nonces in query order. This evaluator
also runs adversaries that repeat a nonce, without aborting; `NonceRespecting` restricts which
adversaries count for security. -/
noncomputable def nonceCpaTranscript (S : NonceEncScheme M K N C)
    (A : NonceCPAAdversary length N C R) (b : Bool) : PMF (Bool × List N) :=
  S.gen.bind fun k => A.coins.bind fun r =>
    (OracleComp.evalLog (fun q => PMF.pure (S.enc k (pick (q.left, q.right) b) q.nonce))
      (A.run r)).map fun t => (t.1, t.2.map fun entry => entry.1.nonce)

/-- **Nonce CPA transcript as a mixture.** For each sampled key and coin value, run the
ciphertext oracle with those values fixed and retain the output and ordered nonce list. -/
theorem nonceCpaTranscript_eq_bind (S : NonceEncScheme M K N C)
    (A : NonceCPAAdversary length N C R) (b : Bool) :
    nonceCpaTranscript S A b = S.gen.bind fun k => A.coins.bind fun r =>
      (OracleComp.evalLog (fun q => PMF.pure (S.enc k (pick (q.left, q.right) b) q.nonce))
        (A.run r)).map (fun t => (t.1, t.2.map fun entry => entry.1.nonce)) := rfl

/-- **Nonce CPA experiment** (Boneh and Shoup, Attack Game 5.3). Output the adversary's guess in
world `b`, forgetting the nonce log. -/
noncomputable def nonceCpaExp (S : NonceEncScheme M K N C)
    (A : NonceCPAAdversary length N C R) (b : Bool) : PMF Bool :=
  (nonceCpaTranscript S A b).map Prod.fst

/-- **Guess distribution from the nonce transcript.** The nonce CPA experiment returns the first
coordinate of the logged experiment, with the same distribution over runs. -/
theorem nonceCpaExp_eq_map (S : NonceEncScheme M K N C)
    (A : NonceCPAAdversary length N C R) (b : Bool) :
    nonceCpaExp S A b = (nonceCpaTranscript S A b).map Prod.fst := rfl

/-- **Nonce-respecting adversary** (Boneh and Shoup, Attack Game 5.3). For each challenge bit,
every transcript in the support of the experiment has a duplicate-free nonce list. This checks
reachable runs, not branches requiring an impossible ciphertext, key, or coin value. -/
def NonceCPAAdversary.NonceRespecting (A : NonceCPAAdversary length N C R)
    (S : NonceEncScheme M K N C) : Prop :=
  ∀ b t, t ∈ (nonceCpaTranscript S A b).support → t.2.Nodup

/-- **Freshness on the nonce log.** An adversary is nonce-respecting exactly when the nonce list
of each supported transcript, in either world, has no repeats. -/
theorem NonceCPAAdversary.nonceRespecting_iff (A : NonceCPAAdversary length N C R)
    (S : NonceEncScheme M K N C) : A.NonceRespecting S ↔
    ∀ b t, t ∈ (nonceCpaTranscript S A b).support → t.2.Nodup := Iff.rfl

/-- **Nonce CPA distinguishing advantage** (Boneh and Shoup, Attack Game 5.3). The absolute
difference between the probabilities of guessing `true` in the left and right worlds. -/
noncomputable def nonceCpaAdvantage (S : NonceEncScheme M K N C)
    (A : NonceCPAAdversary length N C R) : ℝ :=
  advantage (nonceCpaExp S A false) (nonceCpaExp S A true)

/-- **Nonce CPA advantage from the two guess rates.** The distinguishing advantage is the
absolute difference of the rates of a `true` guess, not the bias of a uniform-bit guessing game. -/
theorem nonceCpaAdvantage_eq (S : NonceEncScheme M K N C)
    (A : NonceCPAAdversary length N C R) : nonceCpaAdvantage S A =
    |winProb (nonceCpaExp S A false) - winProb (nonceCpaExp S A true)| := rfl

variable {Msgs Keys Nonces Ciphers Coins : ℕ → Type*} {len : (n : ℕ) → Msgs n → ℕ}

/-- **Nonce CPA security** (Boneh and Shoup, Definition 5.3). Every adversary family in the
supplied admissible class that is nonce-respecting at every security parameter has negligible
nonce CPA distinguishing advantage. To express the computational notion, take `Admissible` to
be the intended efficient (PPT) class. Correctness is not part of this security predicate. -/
def NonceCPASecure (S : (n : ℕ) → NonceEncScheme (Msgs n) (Keys n) (Nonces n) (Ciphers n))
    (Admissible : ((n : ℕ) → NonceCPAAdversary (len n) (Nonces n) (Ciphers n) (Coins n)) → Prop) :
    Prop :=
  AsymptoticallySecure (fun n A => nonceCpaAdvantage (S n) A)
    (fun A => Admissible A ∧ ∀ n, (A n).NonceRespecting (S n))

/-- **Testing an admissible family for nonce CPA security.** Security is equivalent to negligible
advantage for each admissible family that respects nonces at every security parameter. -/
theorem nonceCPASecure_iff
    (S : (n : ℕ) → NonceEncScheme (Msgs n) (Keys n) (Nonces n) (Ciphers n))
    (Admissible : ((n : ℕ) → NonceCPAAdversary (len n) (Nonces n) (Ciphers n) (Coins n)) → Prop) :
    NonceCPASecure S Admissible ↔ ∀ A, Admissible A → (∀ n, (A n).NonceRespecting (S n)) →
      NegligibleAdv (fun n => nonceCpaAdvantage (S n) (A n)) := by
  constructor
  · intro h A ha hf
    exact h A ⟨ha, hf⟩
  · intro h A ha
    exact h A ha.1 ha.2

end Cslib.Crypto.Modes
