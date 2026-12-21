/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.SemanticSecurity
public import CSLibExt.Computability.Circuit.Boolean
public import MathlibExt.Computability.Complexity
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Witness encryption for NP languages

Messages are single bits. Randomized algorithms are deterministic algorithms with a
uniform random tape of polynomially bounded length. The security parameter is supplied
in unary. Circuit distinguishers use the existing Boolean circuit model with fan-in at
most two; their size counts inputs, random inputs, and operation gates.
-/

@[expose] public section

namespace Cslib.Crypto.WitnessEncryption

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.SemanticSecurity
open Cslib.Circuits MetaMathlibExt.ComplexityTheory
open Cslib.Probability.PMF (uniformOfFintype)

/-- Encryption and decryption algorithms for bit messages, with a polynomial bound on
encryption randomness as a function of the security parameter and statement length. -/
structure Algorithms where
  /-- The encryption algorithm on `(unary parameter, statement, message, coins)`. -/
  enc : List Bool × List Bool × Bool × List Bool → List Bool
  /-- The decryption algorithm on `(ciphertext, witness)`. -/
  dec : List Bool × List Bool → Bool
  /-- The polynomial bound on encryption's random-tape length. -/
  randomness : Polynomial ℕ

/-- Both algorithms run in polynomial time on the canonical bitstring encodings. -/
def Efficient (S : Algorithms) : Prop := IsPolyTime S.enc ∧ IsPolyTime S.dec

/-- Encryption with fresh uniform random bits. -/
noncomputable def encrypt (S : Algorithms) (k : ℕ) (x : List Bool) (m : Bool) :
    PMF (List Bool) :=
  (uniformOfFintype (Fin (S.randomness.eval (k + x.length)) → Bool)).map fun r =>
    S.enc (List.replicate k true, x, m, List.ofFn r)

/-- The maximum ciphertext length over both messages and every encryption random tape. -/
def ciphertextLengthBound (S : Algorithms) (k : ℕ) (x : List Bool) : ℕ :=
  Finset.univ.sup fun mr : Bool × (Fin (S.randomness.eval (k + x.length)) → Bool) =>
    (S.enc (List.replicate k true, x, mr.1, List.ofFn mr.2)).length

/-- Perfect correctness on every ciphertext in the support of honest encryption. -/
def Correct (R : List Bool × List Bool → Bool) (S : Algorithms) : Prop :=
  ∀ (k : ℕ) (x w : List Bool), R (x, w) = true →
    ∀ (m : Bool) (ct : List Bool), ct ∈ (encrypt S k x m).support → S.dec (ct, w) = m

/-- The public-key experiment with its public key fixed to the statement. Its dummy
generated secret key imposes no key-generation or public-key correctness requirement. -/
noncomputable def fixedStatementScheme (S : Algorithms) (k : ℕ) (x : List Bool) :
    PKEScheme Bool (List Bool) (List Bool) (List Bool) where
  gen := PMF.pure (x, [])
  enc := encrypt S k
  dec w ct := some (S.dec (ct, w))

/-- The absolute difference of acceptance probabilities for encryptions of `0` and `1` under
the statement `x`. The adversary receives the unary parameter, the ciphertext and a random tape,
but not the statement. A common uniform tape is long enough for every ciphertext; the adversary
receives only its prefix of length `q(k + |ct|)`, its polynomial random-bit budget on that
input. -/
noncomputable def distinguishingAdvantage (S : Algorithms) (k : ℕ) (x : List Bool)
    (q : Polynomial ℕ) (A : List Bool × List Bool × List Bool → Bool) : ℝ :=
  indAdvantage (fixedStatementScheme S k x)
    (uniformOfFintype (Fin (q.eval (k + ciphertextLengthBound S k x)) → Bool))
    (fun _ ct r => A (List.replicate k true, ct,
      (List.ofFn r).take (q.eval (k + ct.length)))) false true

/-- The prerequisite's stronger, unbounded `IndSecure` condition bounds each efficient
experiment as well. It is not used as the definition of computational soundness. -/
theorem distinguishingAdvantage_le_of_indSecure (S : Algorithms) (k : ℕ) (x : List Bool)
    (q : Polynomial ℕ) (A : List Bool × List Bool × List Bool → Bool) (ε : ℝ)
    (h : IndSecure (fixedStatementScheme S k x) (fun _ => 1)
      (uniformOfFintype (Fin (q.eval (k + ciphertextLengthBound S k x)) → Bool)) ε) :
    distinguishingAdvantage S k x q A ≤ ε :=
  h (fun _ ct r => A (List.replicate k true, ct,
    (List.ofFn r).take (q.eval (k + ct.length)))) false true rfl

/-- Fixed-statement soundness: one negligible bound for each PPT adversary works for
every statement outside the language, with a strict inequality at every parameter. The
adversary receives the unary parameter, the ciphertext and its random tape, not the statement. -/
def Sound (L : DecisionProblem) (S : Algorithms) : Prop :=
  ∀ (q : Polynomial ℕ) (A : List Bool × List Bool × List Bool → Bool), IsPolyTime A →
    ∃ ν : ℕ → ℝ,
      Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ)) ν ∧
      ∀ (k : ℕ) (x : List Bool), L x = false → distinguishingAdvantage S k x q A < ν k

/-- A circuit's acceptance game on the ciphertext alone, followed by uniform random inputs.
The statement is not an input. Missing ciphertext bits are padded by zeros. -/
noncomputable def circuitGame (S : Algorithms) (k : ℕ) (x : List Bool) (m : Bool)
    (n r : ℕ) (D : Circuit booleanSignature (n + r) 1) : PMF Bool :=
  (encrypt S k x m).bind fun ct => (uniformOfFintype (Fin r → Bool)).map fun coins =>
    D.eval booleanInterpretation
      (Fin.addCases (fun i : Fin n => ct.getD i.val false) coins) 0

/-- Subexponential soundness against bounded-fan-in Boolean circuits: some `c > 0`
allows size `2^(λ^c)` and bounds distinguishing advantage by `2^(-λ^c)` uniformly
over statements outside the language. The circuit sees only the ciphertext. -/
def SubexponentiallySecure (L : DecisionProblem) (S : Algorithms) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (x : List Bool), L x = false →
    ∀ (n r : ℕ) (D : Circuit booleanSignature (n + r) 1), D.FanInAtMost 2 →
      ((n + r + D.size : ℕ) : ℝ) ≤ Real.rpow 2 (Real.rpow (k : ℝ) c) →
      advantage (circuitGame S k x false n r D) (circuitGame S k x true n r D) ≤
        Real.rpow 2 (-Real.rpow (k : ℝ) c)

/-- **Witness encryption for an NP language.** The first wanted set consists exactly of
polynomial-time encryption and decryption algorithms with perfect correctness for
the witness relation `R` and fixed-statement soundness. For every PPT adversary there
is one negligible `ν` such that, for every `x ∉ L` and every security parameter `λ`,
the absolute difference between its acceptance probabilities on encryptions of the
bits `0` and `1` under `x` is strictly below `ν λ`. The adversary does not choose `x`.

The relation is polynomial-time, polynomially balanced, and recognizes precisely `L`. The
statement is the public key and any accepting witness is a decryption key. The PPT distinguisher
receives the unary security parameter and the ciphertext, with a polynomial random-bit budget in
their total length; it does not receive the statement. The second set consists of the
schemes in the first set for which some `c > 0` works for every `λ` and every `x ∉ L`: each
Boolean circuit of fan-in at most two with `n` data inputs, `r` independent uniform random bits
and `n + r + D.size ≤ 2^(λ^c)` has distinguishing advantage at most `2^(-λ^c)`. Its data inputs
are the first `n` bits of the ciphertext, padded on the right with zeros if needed.

Source: [S. Garg, C. Gentry, A. Sahai and B. Waters, *Witness Encryption and its Applications*
(Definition 3.1)][garg2013witness] (not read; unverified), for correctness and fixed-statement
soundness, with a distinguisher that receives only the ciphertext (not read; unverified). Here
decryption returns a bit; the uniform polynomial-time adversary with its random-bit budget and
correctness on every ciphertext in the support of encryption are this definition's conventions.
[Y. Huang, R. Ilango and H. Ren, *NP-Hardness of Approximating Meta-Complexity: A Cryptographic
Approach* (Definition 2.1)][huang2023nphardness] (not read; unverified), for subexponential
circuit security; the padded ciphertext input, the size accounting and the exact bounds at every
parameter are conventions of this definition. -/
def_wanted witnessEncryption (L : DecisionProblem) (R : List Bool × List Bool → Bool)
    (hNP : L ∈ NP) (hR : IsPolyTime R) (p : Polynomial ℕ)
    (hbalanced : ∀ x w : List Bool, R (x, w) = true → w.length ≤ p.eval x.length)
    (hL : ∀ x : List Bool, L x = true ↔ ∃ w : List Bool, R (x, w) = true) :
    {WE : Set Algorithms × Set Algorithms //
      (∀ S : Algorithms, S ∈ WE.1 ↔ Efficient S ∧ Correct R S ∧ Sound L S) ∧
      (∀ S : Algorithms, S ∈ WE.2 ↔ S ∈ WE.1 ∧ SubexponentiallySecure L S)}

end Cslib.Crypto.WitnessEncryption
