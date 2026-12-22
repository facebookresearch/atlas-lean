/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions.LWE

/-!
# Learning parity with noise

Distributions and experiments for learning parity with noise (LPN) as learning with errors over
`ZMod 2`, and their construction.

## Main definitions

- `LPN τ m hm S Admissible`: the data specifying learning parity with noise at noise rate `τ`:
  the noise law on `ZMod 2`, which gives `1` probability `τ`, and the samples, the search
  experiment, the decision advantage, the decision assumption and the error-secret samples, each
  determined by the noise law.
- `learningParityWithNoiseOfLeOne`: this data for any noise rate `τ ≤ 1`.
- `learningParityWithNoise`: this data for a noise rate `0 < τ < 1/2`.

## Implementation notes

The noise law is `PMF.ofFintype` of the weights `τ` at `1` and `1 - τ` at `0`, the Bernoulli law
of rate `τ` carried from the booleans to `ZMod 2`; the other components are the experiments of
`CSLibExt.Crypto.PublicKey.Assumptions.LWE` at modulus `2` with this noise. The construction
needs only `τ ≤ 1`: no law on `ZMod 2` gives `1` a probability above `1`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions

open Cslib.Probability.PMF (uniformOfFintype)
open scoped Matrix NNReal ENNReal

/-- The data specifying learning parity with noise, with arithmetic in `ZMod 2`. The noise law
`noise` gives `1` probability `τ` and `0` probability `1 - τ`. For a fixed secret
`s ∈ (ZMod 2)ⁿ`, `samples n s` is the law of `(A, A s + e)`, where `A` is a uniform
`m n × n` binary matrix and `e` has `m n` independent entries drawn from `noise`. The search
experiment `searchGame n F` is `lweSearchGame noise F`: it draws `A`, a uniform secret and
uniform coins in `S n`, gives the solver `F` the samples and the coins, and tests whether it
returns the secret. The decision advantage `decisionAdvantage n D` is `lweAdvantage noise D`,
the absolute difference between the probabilities that the distinguisher `D` outputs `1` on
`(A, A s + e)` with a uniform secret `s` and on a uniform pair `(A, u)`. The decision
assumption `decisionAssumption` is `DecisionLWE` with modulus `2`, noise law `noise` in every
dimension and the admissible distinguisher families `Admissible`. In the error-secret variant,
`errorSecretSamples n` is the law of `(s, (A, A s + e))` when each coordinate of `s` is drawn
independently from `noise` and the samples are then drawn as in `samples n s`. -/
structure LPN (τ : ℝ≥0) (m : ℕ → ℕ)
    (hm : ∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n)
    (S : ℕ → Type*) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (Admissible : ((n : ℕ) → Matrix (Fin (m n)) (Fin n) (ZMod 2) →
      (Fin (m n) → ZMod 2) → S n → Bool) → Prop) where
  /-- The noise law on `ZMod 2`. -/
  noise : PMF (ZMod 2)
  noise_one : noise 1 = (τ : ℝ≥0∞)
  noise_zero : noise 0 = ((1 - τ : ℝ≥0) : ℝ≥0∞)
  /-- The law of the samples, for each dimension `n` and secret `s`. -/
  samples : (n : ℕ) → (Fin n → ZMod 2) →
    PMF (Matrix (Fin (m n)) (Fin n) (ZMod 2) × (Fin (m n) → ZMod 2))
  samples_eq : ∀ n s, samples n s =
    (uniformOfFintype (Matrix (Fin (m n)) (Fin n) (ZMod 2))).bind fun A =>
      (lweErrors noise (m n)).map fun e => (A, A *ᵥ s + e)
  /-- The search experiment of a solver, for each dimension `n`. -/
  searchGame : (n : ℕ) →
    (Matrix (Fin (m n)) (Fin n) (ZMod 2) → (Fin (m n) → ZMod 2) →
      S n → Fin n → ZMod 2) → PMF Bool
  searchGame_eq : ∀ n F, searchGame n F = lweSearchGame noise F
  /-- The decision advantage of a distinguisher, for each dimension `n`. -/
  decisionAdvantage : (n : ℕ) →
    (Matrix (Fin (m n)) (Fin n) (ZMod 2) → (Fin (m n) → ZMod 2) → S n → Bool) → ℝ
  decisionAdvantage_eq : ∀ n D, decisionAdvantage n D = lweAdvantage noise D
  /-- The decision assumption. -/
  decisionAssumption : Prop
  decisionAssumption_eq : decisionAssumption =
    DecisionLWE m (fun _ => 2) hm
      ⟨Polynomial.C 2, fun n => by simp⟩ (fun _ => noise) S Admissible
  /-- The law of a secret drawn from the noise law with its samples, for each dimension `n`. -/
  errorSecretSamples : (n : ℕ) →
    PMF ((Fin n → ZMod 2) ×
      (Matrix (Fin (m n)) (Fin n) (ZMod 2) × (Fin (m n) → ZMod 2)))
  errorSecretSamples_eq : ∀ n, errorSecretSamples n =
    (lweErrors noise n).bind fun s => (samples n s).map fun p => (s, p)

/-- **Learning parity with noise for a noise rate at most one.** Let $\tau$ be a real number
with $0 \le \tau \le 1$, let $m(n)$ be a number of samples for each dimension $n$, bounded by a
polynomial in $n$, let $S_n$ be a finite nonempty set of coins for each $n$, and fix a class of
admissible distinguisher families, each giving for every $n$ a map $D_n$ from a matrix in
$\mathbb{Z}_2^{m(n) \times n}$, a vector in $\mathbb{Z}_2^{m(n)}$ and coins in $S_n$ to a bit.
This is the learning-parity-with-noise data for these parameters, with arithmetic in
$\mathbb{Z}_2$:

- the noise law $\chi$ on $\mathbb{Z}_2$ gives $1$ probability $\tau$ and $0$ probability
  $1 - \tau$;
- for a secret $s \in \mathbb{Z}_2^n$, the samples are the law of $(A, As + e)$, where the
  matrix $A \in \mathbb{Z}_2^{m(n) \times n}$ is uniform and the entries of
  $e \in \mathbb{Z}_2^{m(n)}$ are drawn from $\chi$, all independently;
- the search experiment for a solver $F$, which maps a matrix in $\mathbb{Z}_2^{m(n) \times n}$,
  a vector in $\mathbb{Z}_2^{m(n)}$ and coins in $S_n$ to a vector in $\mathbb{Z}_2^n$, draws
  $A$, a secret $s \in \mathbb{Z}_2^n$ and coins $c \in S_n$ uniformly and $e$ as above, all
  independently, and outputs $1$ when $F(A, As + e, c) = s$;
- the decision advantage of a distinguisher $D$ in dimension $n$ is
  $|\Pr[D(A, As + e, c) = 1] - \Pr[D(A, u, c) = 1]|$, where $A$, $s \in \mathbb{Z}_2^n$,
  $u \in \mathbb{Z}_2^{m(n)}$ and $c \in S_n$ are uniform and $e$ is drawn as above, all
  independently;
- the decision assumption holds when every admissible family $(D_n)$ has negligible decision
  advantage, as a function of $n$;
- the error-secret samples are the law of $(s, (A, As + e))$, where the entries of
  $s \in \mathbb{Z}_2^n$ are drawn from $\chi$, independently, and the pair $(A, As + e)$ is then
  drawn from the samples for $s$.

Source: derived here. -/
noncomputable def learningParityWithNoiseOfLeOne (τ : ℝ≥0) (hτ : τ ≤ 1) (m : ℕ → ℕ)
    (hm : ∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n)
    (S : ℕ → Type*) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (Admissible : ((n : ℕ) → Matrix (Fin (m n)) (Fin n) (ZMod 2) →
      (Fin (m n) → ZMod 2) → S n → Bool) → Prop) : LPN τ m hm S Admissible :=
  let noise : PMF (ZMod 2) :=
    PMF.ofFintype (fun x => if x = 1 then (τ : ℝ≥0∞) else ((1 - τ : ℝ≥0) : ℝ≥0∞)) (by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
      simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
      rw [← ENNReal.coe_add, tsub_add_cancel_of_le hτ, ENNReal.coe_one])
  let samples : (n : ℕ) → (Fin n → ZMod 2) →
      PMF (Matrix (Fin (m n)) (Fin n) (ZMod 2) × (Fin (m n) → ZMod 2)) := fun n s =>
    (uniformOfFintype (Matrix (Fin (m n)) (Fin n) (ZMod 2))).bind fun A =>
      (lweErrors noise (m n)).map fun e => (A, A *ᵥ s + e)
  { noise := noise
    noise_one := by simp [noise]
    noise_zero := by simp [noise]
    samples := samples
    samples_eq := fun _ _ => rfl
    searchGame := fun _ F => lweSearchGame noise F
    searchGame_eq := fun _ _ => rfl
    decisionAdvantage := fun _ D => lweAdvantage noise D
    decisionAdvantage_eq := fun _ _ => rfl
    decisionAssumption :=
      DecisionLWE m (fun _ => 2) hm ⟨Polynomial.C 2, fun n => by simp⟩ (fun _ => noise) S
        Admissible
    decisionAssumption_eq := rfl
    errorSecretSamples := fun n =>
      (lweErrors noise n).bind fun s => (samples n s).map fun p => (s, p)
    errorSecretSamples_eq := fun _ => rfl }

-- The construction is `learningParityWithNoiseOfLeOne`, which needs only `τ ≤ 1`; the positivity
-- of the noise rate is not used.
set_option linter.unusedVariables false in
/-- **Learning parity with noise.** For each dimension `n`, a secret `s ∈ 𝔽₂ⁿ` and noise rate
`0 < τ < 1/2`, the sample distribution consists of `m n` independent pairs
`(aᵢ, ⟨aᵢ, s⟩ + eᵢ)`, where each `aᵢ` is uniform and each `eᵢ` is an independent Bernoulli
bit of rate `τ`. Samples are rows of a matrix, and arithmetic is in `ZMod 2`.

Search LPN is the existing `lweSearchGame` at modulus `2` with this noise: it draws the secret
uniformly and tests whether the solver recovers it. The sample count is polynomially bounded
by `hm`. Decision LPN is measured by `lweAdvantage`, comparing these samples with uniform pairs;
its decision assumption is the corresponding instance of `DecisionLWE`. As in that definition,
`Admissible` specifies the intended polynomial-time distinguisher families; the assumption is
vacuous if none are admissible. The coin types `S n` are finite and nonempty.

The error-secret variant independently draws each secret coordinate from the same Bernoulli
law as the errors. `errorSecretSamples` records the secret together with its samples; the
samples given to an algorithm are its second marginal.

Source: A. Blum, M. Furst, M. Kearns and R. J. Lipton, *Cryptographic Primitives Based on Hard
Learning Problems*, Advances in Cryptology — CRYPTO 1993, LNCS 773 (1994); C. Peikert,
*A Decade of Lattice Cryptography*, Foundations and Trends in Theoretical Computer Science
10(4) (2016), Section 4.2.1. -/
@[nolint unusedArguments]
noncomputable def learningParityWithNoise (τ : ℝ≥0) (hτ_pos : 0 < τ) (hτ_half : τ < 1 / 2)
    (m : ℕ → ℕ) (hm : ∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n)
    (S : ℕ → Type*) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (Admissible : ((n : ℕ) → Matrix (Fin (m n)) (Fin n) (ZMod 2) →
      (Fin (m n) → ZMod 2) → S n → Bool) → Prop) : LPN τ m hm S Admissible :=
  learningParityWithNoiseOfLeOne τ (hτ_half.le.trans (by norm_num)) m hm S Admissible

end Cslib.Crypto.PublicKey.Assumptions
