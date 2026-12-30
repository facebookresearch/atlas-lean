/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Oracle
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Data.Nat.Log

/-!
# Perfect zero-knowledge PCPs

PCP systems over families of finite alphabets, with randomized provers and adaptive verifiers,
black-box perfect zero knowledge against adaptive verifiers that make a bounded number of queries,
and the classes of decision problems with such systems. The definitions follow the ATLAS article
*Perfect zero-knowledge probabilistically checkable proofs*, whose remarks say where they depart
from the source.

## Modelling choices

* The prover, the verifier and the simulator are probabilistic oracle algorithms. As in
  `Cslib.Complexity.Classes.evalOracle`, a polynomial-time map chooses each step from the input and
  the replies received so far. Here the algorithm also tosses its coins one at a time and decides
  itself when to halt, so that it learns none of the bounds on its steps, coins and calls. These
  bounds may be arbitrary functions of the input length, such as the query bound `q*`.
* After `i` steps the algorithm sees the first `i` bits of each of its `i` replies. So a long reply
  takes time to read, and `t` steps on an input of length `n` take time polynomial in `n + t`,
  whatever the lengths of the replies.
* A system records its prover by the law of the proof for each pair `(x, w)`. One probabilistic
  algorithm, with no bound on its number of steps, must have these laws on the pairs in the
  relation. The probability that it outputs a word is the supremum over `T` of the probability that
  it does so within `T` steps. `PCPSystem.IsEfficient` asks for an algorithm with these laws that
  runs in polynomial time. `PCPSystem.IsNonadaptive` asks that the verdict depend only on the
  input, the coins and the symbols at exactly `q n` positions, chosen from the input and the coins,
  and that polynomial-time maps compute the positions and the verdict. The classes require neither.
* A malicious verifier is a computation of `Cslib.Crypto.Framework.OracleComp`, with no bound on its
  running time. The simulator has access only to the next query that the verifier makes after a
  given list of answers.
* An alphabet comes with an encoding of its symbols as bitstrings, in which the oracle answers.
* The article assumes `1 ≤ q* n`. `PCPSystem.IsBlackBoxPZK` and `PZKPCPOver` make sense without
  this, and `PZKPCP` imposes it. The article's `log q*` is `Nat.log 2 (q* n)`. Both are `0` when
  `q* n = 1`, and otherwise they agree up to a constant factor, which the bounds up to constants in
  the classes absorb.

## References

* [T. Gur, J. O'Connor and N. Spooner, *A Zero-Knowledge PCP Theorem* (arXiv:2411.07972v1,
  Sections 2.2 and 2.3) (not read; unverified)][gur2025zkpcp].
-/

@[expose] public section

namespace Cslib.Complexity.PCP

open Computability MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Crypto.Framework

/-! ### Probabilistic oracle algorithms -/

/-- **Step of a probabilistic oracle algorithm.** One of four: a computation without interaction,
the toss of a coin, a call of the oracle on a bitstring $y$, or a halt with a bitstring $y$ as
output. -/
inductive OracleStep where
  | compute
  | toss
  | call (y : List Bool)
  | halt (y : List Bool)

/-- **Bitstring encoding of steps.** The encoding of a step is the empty bitstring for a
computation, $0$ for a coin toss, $10y$ for a call on $y$ and $11y$ for a halt with output $y$.
Decoding fails on every other bitstring. -/
instance instBitstringEncodingOracleStep : BitstringEncoding OracleStep where
  encode
    | .compute => []
    | .toss => [false]
    | .call y => true :: false :: y
    | .halt y => true :: true :: y
  decode
    | [] => some .compute
    | [false] => some .toss
    | true :: false :: y => some (.call y)
    | true :: true :: y => some (.halt y)
    | _ => none
  decode_encode s := by cases s <;> rfl

/-- **Run of an oracle algorithm.** Let $\nu$ be a map from pairs of a bitstring and a list of
bitstrings to steps, $O$ a partial function from bitstrings to bitstrings, the oracle, and $x$ a
bitstring, the input. For a number $t$ of steps, a bitstring $\rho$ of coins, a number $c$ of calls
and a list $h = (h_1, \dots, h_k)$ of replies, the run returns a bitstring or fails, by recursion on
$t$. It fails if $t = 0$. Otherwise it takes the step that $\nu$ gives on $x$ and the list of the
replies $h_i$, each cut to its first $k$ bits:

- for a computation, it goes on with $t - 1$ steps and the empty bitstring appended to $h$;
- for a coin toss, it fails if $\rho$ is empty, and otherwise goes on with $t - 1$ steps, the first
  bit of $\rho$ removed, and that bit appended to $h$ as a reply;
- for a call on $y$, it fails if $c = 0$ or $O(y)$ is undefined, and otherwise goes on with $t - 1$
  steps, $c - 1$ calls and $O(y)$ appended to $h$;
- for a halt with output $y$, it returns $y$. -/
def runOracle (next : List Bool × List (List Bool) → OracleStep)
    (O : List Bool → Option (List Bool)) (x : List Bool) :
    (time : ℕ) → (coins : List Bool) → (calls : ℕ) → (replies : List (List Bool)) →
      Option (List Bool)
  | 0, _, _, _ => none
  | time + 1, coins, calls, replies =>
    match next (x, replies.map (List.take replies.length)), coins, calls with
    | .compute, coins, calls => runOracle next O x time coins calls (replies ++ [[]])
    | .toss, b :: coins, calls => runOracle next O x time coins calls (replies ++ [[b]])
    | .toss, [], _ => none
    | .call y, coins, calls + 1 =>
      (O y).bind fun a => runOracle next O x time coins calls (replies ++ [a])
    | .call _, _, 0 => none
    | .halt y, _, _ => some y

/-- **Output law of a probabilistic oracle algorithm.** For a step map $\nu$, an oracle $O$, an
input $x$ and natural numbers $t$, $r$ and $c$, the law of the result, a bitstring or a failure, of
the run with $t$ steps, coins $\rho$, $c$ calls and no replies yet, where $\rho$ is a uniformly
random bitstring of length $r$. -/
noncomputable def oracleLaw (next : List Bool × List (List Bool) → OracleStep)
    (O : List Bool → Option (List Bool)) (x : List Bool) (time coins calls : ℕ) :
    PMF (Option (List Bool)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin coins → Bool)).map fun ρ =>
    runOracle next O x time (List.ofFn ρ) calls []

/-! ### Proof oracles and black-box access to a verifier -/

/-- **Oracle access to a proof.** Let $\Gamma$ be a type with a bitstring encoding and
$\pi : \{0, \dots, \ell - 1\} \to \Gamma$ a proof of length $\ell$. The oracle decodes a bitstring
as a natural number $i$, with the binary decoding of Mathlib, which is defined on every bitstring.
It returns the encoding of $\pi(i)$ if $i < \ell$, and is undefined otherwise. -/
def proofOracle {Γ : Type} [BitstringEncoding Γ] {ℓ : ℕ} (π : Fin ℓ → Γ) (y : List Bool) :
    Option (List Bool) :=
  if h : decodeNat y < ℓ then some (bitEncode (π ⟨decodeNat y, h⟩)) else none

/-- **Next query of a deterministic oracle algorithm.** The query that the algorithm makes after its
first $k$ queries have received the answers $a_1, \dots, a_k$, in this order, or nothing if with
these answers it stops after at most $k$ queries. -/
def nextQuery {X Y α : Type} : OracleComp X Y α → List Y → Option X
  | .pure _, _ => none
  | .liftBind x _, [] => some x
  | .liftBind _ k, a :: as => nextQuery (k a) as

/-- **View of a deterministic oracle algorithm.** For a deterministic adaptive oracle algorithm $V$
and a function $\pi$ that answers its queries, the list of the answers $\pi(x)$ to the queries $x$
that $V$ makes, in order and with repetitions. -/
def view {X Y α : Type} (V : OracleComp X Y α) (π : X → Y) : List Y :=
  (V.queries π).map π

/-- **Black-box access to a verifier.** Let $V$ be a deterministic adaptive oracle algorithm that
queries positions below $\ell$ and receives symbols of $\Gamma$. On a bitstring that decodes as a
list of symbols, the oracle returns the encoding of a list of natural numbers: its only entry is the
position that $V$ queries after receiving these symbols as answers, and it is empty if $V$ has
stopped by then. The oracle is undefined on every other bitstring. -/
def blackBox {Γ : Type} [BitstringEncoding Γ] {ℓ : ℕ} (V : OracleComp (Fin ℓ) Γ Unit)
    (y : List Bool) : Option (List Bool) :=
  (bitDecode y : Option (List Γ)).map fun as =>
    bitEncode ((nextQuery V as).map Fin.val).toList

/-! ### PCP systems -/

/-- **Output law of a verifier on a proof.** The output law of the oracle algorithm with step map
$V$ on an input $x$ of length $n$, with oracle access to the proof $\pi$, $t(n)$ steps, $r(n)$ coins
and $q(n)$ calls. -/
noncomputable def verifierLaw {Γ : Type} [BitstringEncoding Γ] {ℓ : ℕ}
    (V : List Bool × List (List Bool) → OracleStep) (t : Polynomial ℕ) (r q : ℕ → ℕ)
    (x : List Bool) (π : Fin ℓ → Γ) : PMF (Option (List Bool)) :=
  oracleLaw V (proofOracle π) x (t.eval x.length) (r x.length) (q x.length)

/-- **PCP system.** Let $R$ be a set of pairs of bitstrings,
$\Gamma = (\Gamma(n))_{n \in \mathbb{N}}$ a family of types with bitstring encodings, and
$r, q : \mathbb{N} \to \mathbb{N}$. A PCP system for $R$ over $\Gamma$ with randomness complexity
$r$ and query complexity $q$ requires every $\Gamma(n)$ to be finite, and consists of

- a proof length $\ell : \mathbb{N} \to \mathbb{N}$: a proof for an input of length $n$ is a
  function $\{0, \dots, \ell(n) - 1\} \to \Gamma(n)$;
- a prover: for every pair $(x, w)$ of bitstrings, a probability distribution $P(x, w)$ on the
  proofs for $x$, such that one probabilistic algorithm has these laws on $R$. That is, there is a
  polynomial-time computable step map such that, for every $(x, w) \in R$ and every bitstring $y$,
  the supremum over $T$ of the probability that the algorithm on the encoding of $(x, w)$ outputs
  $y$ within $T$ steps, without oracle calls, is the probability that $y$ encodes the list of the
  symbols of a proof with law $P(x, w)$. The number of steps has no bound;
- a verifier: a polynomial-time computable step map and a polynomial $t$ with natural-number
  coefficients such that, on every input of length $n$ and with every proof for it as the oracle,
  the algorithm halts within $t(n)$ steps, with at most $r(n)$ coin tosses and at most $q(n)$
  queries, all to positions below $\ell(n)$. It accepts when its output is the bit $1$.

If $(x, w) \in R$, the verifier accepts a proof drawn from $P(x, w)$ with probability $1$. If
$(x, w) \notin R$ for every $w$, it accepts every proof for $x$ with probability at most $1/2$.

Source: [T. Gur, J. O'Connor and N. Spooner, *A Zero-Knowledge PCP Theorem* (arXiv:2411.07972v1,
Section 2.2, Definitions 2.1 and 2.3) (not read; unverified)][gur2025zkpcp]. -/
structure PCPSystem (R : Set (List Bool × List Bool)) (Γ : ℕ → Type)
    [∀ n, BitstringEncoding (Γ n)] (r q : ℕ → ℕ) where
  /-- Every alphabet is finite. -/
  finite_alphabet : ∀ n, Finite (Γ n)
  /-- A proof for an input of length `n` assigns a symbol of `Γ n` to each of the positions
  `0, …, proofLength n - 1`. -/
  proofLength : ℕ → ℕ
  /-- The prover, which may be randomized: the law of the proof on input `(x, w)`. -/
  prover : ∀ x _w : List Bool, PMF (Fin (proofLength x.length) → Γ x.length)
  /-- One probabilistic algorithm has the laws of the prover on the pairs `(x, w) ∈ R`. Each of its
  steps is computed in polynomial time, and the number of steps has no bound: for every word `y`,
  the supremum over `T` of the probability that the algorithm outputs `y` within `T` steps is the
  probability that `y` encodes the proof. -/
  prover_algorithm : ∃ A : List Bool × List (List Bool) → OracleStep, IsPolyTime A ∧
    ∀ x w : List Bool, (x, w) ∈ R → ∀ y : List Bool,
      ⨆ T, oracleLaw A (fun _ => none) (bitEncode (x, w)) T T 0 (some y) =
        ((prover x w).map fun π => bitEncode (List.ofFn π)) y
  /-- The verifier, a probabilistic oracle algorithm. -/
  verifier : List Bool × List (List Bool) → OracleStep
  /-- Each step of the verifier is computed in polynomial time. -/
  verifier_polyTime : IsPolyTime verifier
  /-- The polynomial that bounds the number of steps of the verifier in the input length. -/
  time : Polynomial ℕ
  /-- On every input and every proof the verifier halts within its time bound, after at most `r n`
  coin tosses and at most `q n` queries, all to positions of the proof. -/
  halts : ∀ (x : List Bool) (π : Fin (proofLength x.length) → Γ x.length),
    verifierLaw verifier time r q x π none = 0
  /-- Completeness: on `(x, w) ∈ R` the prover's proof is accepted with probability `1`. -/
  complete : ∀ x w : List Bool, (x, w) ∈ R →
    ((prover x w).bind (verifierLaw verifier time r q x)) (some [true]) = 1
  /-- Soundness: if `x` is not in the language of `R`, every proof is accepted with probability at
  most `1 / 2`. -/
  sound : ∀ x : List Bool, (∀ w, (x, w) ∉ R) → ∀ π : Fin (proofLength x.length) → Γ x.length,
    verifierLaw verifier time r q x π (some [true]) ≤ 1 / 2

namespace PCPSystem

variable {R : Set (List Bool × List Bool)} {Γ : ℕ → Type} [∀ n, BitstringEncoding (Γ n)]
  {r q : ℕ → ℕ} (P : PCPSystem R Γ r q)

/-- **Efficient PCP system.** A PCP system for $R$ with prover $P$ is *efficient* when there are a
polynomial-time computable step map and a polynomial $t$ with natural-number coefficients such that,
for every $(x, w) \in R$ with encoding $z$, the algorithm on input $z$, with $t(|z|)$ steps,
$t(|z|)$ coins and no oracle calls, outputs the encoding of the list of the symbols of a proof with
law $P(x, w)$.

Source: [T. Gur, J. O'Connor and N. Spooner, *A Zero-Knowledge PCP Theorem* (arXiv:2411.07972v1,
Section 2.2, Definitions 2.1 and 2.3) (not read; unverified)][gur2025zkpcp]. -/
def IsEfficient : Prop :=
  ∃ (A : List Bool × List (List Bool) → OracleStep) (t : Polynomial ℕ), IsPolyTime A ∧
    ∀ x w : List Bool, (x, w) ∈ R →
      let z := bitEncode (x, w)
      oracleLaw A (fun _ => none) z (t.eval z.length) (t.eval z.length) 0 =
        (P.prover x w).map fun π => some (bitEncode (List.ofFn π))

/-- **Nonadaptive PCP system.** A PCP system with randomness complexity $r$ and query complexity $q$
is *nonadaptive* when there are polynomial-time computable maps $Q$ and $D$ such that, for every
input $x$ of length $n$ and every bitstring $\rho$ of length $r(n)$, $Q(x, \rho)$ is a list of
exactly $q(n)$ positions of the proofs for $x$, with repetitions allowed, and for every proof $\pi$
for $x$ the verifier with coins $\rho$ accepts $\pi$ if and only if $D(x, a, \rho)$ is true, where
$a$ lists the encodings of the symbols of $\pi$ at the positions in $Q(x, \rho)$, in order.

Source: [T. Gur, J. O'Connor and N. Spooner, *A Zero-Knowledge PCP Theorem* (arXiv:2411.07972v1,
Section 2.2, Definitions 2.1 and 2.3) (not read; unverified)][gur2025zkpcp]. -/
def IsNonadaptive : Prop :=
  ∃ (Q : List Bool × List Bool → List ℕ) (D : List Bool × List (List Bool) × List Bool → Bool),
    IsPolyTime Q ∧ IsPolyTime D ∧ ∀ (x : List Bool) (ρ : Fin (r x.length) → Bool),
      ∃ l : List (Fin (P.proofLength x.length)), l.length = q x.length ∧
        Q (x, List.ofFn ρ) = l.map Fin.val ∧ ∀ π : Fin (P.proofLength x.length) → Γ x.length,
          runOracle P.verifier (proofOracle π) x (P.time.eval x.length) (List.ofFn ρ)
              (q x.length) [] = some [true] ↔
            D (x, l.map fun i => bitEncode (π i), List.ofFn ρ) = true

/-- **Black-box perfect zero knowledge.** Let $q^* : \mathbb{N} \to \mathbb{N}$. A PCP system for
$R$ with prover $P$ is *black-box perfect zero knowledge* with query bound $q^*$ when there are a
polynomial-time computable step map $S$, the simulator, and a polynomial $t$ with natural-number
coefficients such that the following holds for every input $x$ of length $n$ and every deterministic
adaptive oracle algorithm $V^*$ that queries positions of the proofs for $x$ and makes at most
$q^*(n)$ queries, whatever the answers. On input $x$ with black-box access to $V^*$, with
$t(n + q^*(n))$ steps, as many coins and as many calls, the simulator fails with probability $0$,
and for every $w$ with $(x, w) \in R$ its output has the law of the encoding of the view of $V^*$ on
a proof drawn from $P(x, w)$. This is the formulation of the ATLAS article *Perfect zero-knowledge
probabilistically checkable proofs*, without its condition $q^*(n) \ge 1$. The remarks of the
article say where it departs from the source.

Source: [T. Gur, J. O'Connor and N. Spooner, *A Zero-Knowledge PCP Theorem* (arXiv:2411.07972v1,
Section 2.3, Definitions 2.9, 2.11 and 2.14) (not read; unverified)][gur2025zkpcp]. -/
def IsBlackBoxPZK (qStar : ℕ → ℕ) : Prop :=
  ∃ (S : List Bool × List (List Bool) → OracleStep) (t : Polynomial ℕ), IsPolyTime S ∧
    ∀ (x : List Bool) (V : OracleComp (Fin (P.proofLength x.length)) (Γ x.length) Unit),
      FreeM.IsQueryBounded (qStar x.length) V →
        let T := t.eval (x.length + qStar x.length)
        oracleLaw S (blackBox V) x T T T none = 0 ∧
          ∀ w : List Bool, (x, w) ∈ R → oracleLaw S (blackBox V) x T T T =
            (P.prover x w).map fun π => some (bitEncode (view V π))

end PCPSystem

/-! ### The classes -/

/-- **Perfect zero-knowledge PCPs with one query bound.** For
$q^*, r, q : \mathbb{N} \to \mathbb{N}$ and a family $\Gamma$ of types with bitstring encodings, the
class $\mathrm{PZK\text{-}PCP}_{q^*, \Gamma}[r, q]$ consists of the decision problems $L$ for which
there are a set $R$ of pairs of bitstrings, such that $L(x)$ is true if and only if $(x, w) \in R$
for some $w$, and a PCP system for $R$ over $\Gamma$ that is black-box perfect zero knowledge with
query bound $q^*$ and whose randomness complexity $r'$ and query complexity $q'$ satisfy
$r'(n) \le c\,r(n)$ and $q'(n) \le c\,q(n)$ for some constant $c$ and all sufficiently large $n$.
This is the formulation of the ATLAS article *Perfect zero-knowledge probabilistically checkable
proofs*, without its condition $q^*(n) \ge 1$. The remarks of the article say where it departs from
the source.

Source: [T. Gur, J. O'Connor and N. Spooner, *A Zero-Knowledge PCP Theorem* (arXiv:2411.07972v1,
Section 2.3, Definition 2.12) (not read; unverified)][gur2025zkpcp]. -/
def PZKPCPOver (qStar : ℕ → ℕ) (Γ : ℕ → Type) [∀ n, BitstringEncoding (Γ n)] (r q : ℕ → ℕ) :
    DecisionComplexityClass :=
  {L | ∃ (R : Set (List Bool × List Bool)) (r' q' : ℕ → ℕ) (P : PCPSystem R Γ r' q'),
    (∀ x, L x = true ↔ ∃ w, (x, w) ∈ R) ∧
    (∃ c N, ∀ n ≥ N, r' n ≤ c * r n ∧ q' n ≤ c * q n) ∧ P.IsBlackBoxPZK qStar}

/-- **Perfect zero-knowledge PCPs.** Let $\Gamma = (\Gamma(n))_{n \in \mathbb{N}}$ be a family of
finite alphabets, whose symbols are encoded as bitstrings, and let $R$ be a relation on bitstrings.
A *PCP system* for $R$ over $\Gamma$ with randomness complexity $r : \mathbb{N} \to \mathbb{N}$ and
query complexity $q : \mathbb{N} \to \mathbb{N}$ consists of

- a proof length $\ell(n)$: a proof for an input of length $n$ is a function
  $\pi : \{0, \dots, \ell(n) - 1\} \to \Gamma(n)$;
- a prover $P$, a probabilistic algorithm with no bound on its running time that, on every input
  $(x, w) \in R$, halts with probability $1$ and outputs a proof for $x$. The system records the
  prover by the law $P(x, w)$ of this proof;
- a verifier $V$, a probabilistic polynomial-time oracle algorithm that, on every input $x$ of
  length $n$ and with every proof $\pi$ as its oracle, tosses at most $r(n)$ fair coins and makes
  at most $q(n)$ queries, all to positions below $\ell(n)$. It accepts when it outputs the bit $1$.

If $(x, w) \in R$, then $V$ accepts a proof $\pi \leftarrow P(x, w)$ with probability $1$. If
$(x, w) \notin R$ for every $w$, then $V$ accepts every proof with probability at most $1/2$.

The system is *black-box perfect zero knowledge* with query bound $q^*$ when there are a
probabilistic oracle algorithm $S$ and a polynomial $t$ such that, for every $x$ of length $n$ and
every deterministic adaptive algorithm $V^*$ that makes at most $q^*(n)$ queries to a proof whatever
the answers, $S$ on input $x$ with oracle access to $V^*$ halts within $t(n + q^*(n))$ steps and,
for every $w$ with $(x, w) \in R$, outputs a list of symbols with the law of the *view* of $V^*$,
the list of the answers to its queries, when the proof is $\pi \leftarrow P(x, w)$. The oracle takes
a list of answers and returns the query that $V^*$ makes next, or reports that $V^*$ has stopped.
Each call to it is one step, and $S$ calls it only on lists of symbols of $\Gamma(n)$.

The class $\mathrm{PZK\text{-}PCP}_{q^*, \Gamma}[r, q]$ consists of the decision problems $L$ for
which some relation $R$ satisfies $L(x) \iff \exists w,\ (x, w) \in R$ and has a PCP system over
$\Gamma$ that is black-box perfect zero knowledge with query bound $q^*$ and whose randomness and
query complexities $r'$ and $q'$ satisfy $r'(n) \le c\,r(n)$ and $q'(n) \le c\,q(n)$ for some
constant $c$ and all sufficiently large $n$. The class $\mathrm{PZK\text{-}PCP}[r, q]$ is

$$\bigcap_{q^*} \mathrm{PZK\text{-}PCP}_{q^*, \{0, 1\}}[r + \lfloor \log_2 q^* \rfloor, q],$$

where $q^*$ ranges over all functions $\mathbb{N} \to \mathbb{N}$, computable or not, such that
$1 \le q^*(n) \le 2^{p(n)}$ for all $n$ and some polynomial $p$. The classes require neither an
efficient prover nor a nonadaptive verifier.

A probabilistic oracle algorithm is given by a polynomial-time computable map. After $i$ steps the
map takes the input and the first $i$ bits of each of the $i$ replies so far, and chooses the next
step: compute on (the reply is empty), toss a fair coin (the reply is the outcome), call the oracle
on a word (the reply is the answer), or halt with an output word. The algorithm runs in polynomial
time when it halts within polynomially many steps in the length of the input.

The formulation is that of the ATLAS article *Perfect zero-knowledge probabilistically checkable
proofs*, which departs from the source in three ways: the malicious verifiers are deterministic and
their view holds only the answers, the simulator may take time polynomial in $n + q^*(n)$, and the
classes use the black-box notion of zero knowledge (not read; unverified).

Source: [T. Gur, J. O'Connor and N. Spooner, *A Zero-Knowledge PCP Theorem* (arXiv:2411.07972v1,
Definitions 2.1, 2.3, 2.9–2.12 and 2.14) (not read; unverified)][gur2025zkpcp]. -/
def PZKPCP (r q : ℕ → ℕ) : DecisionComplexityClass :=
  ⋂ qStar ∈ {s : ℕ → ℕ | ∃ p : Polynomial ℕ, ∀ n, 1 ≤ s n ∧ s n ≤ 2 ^ p.eval n},
    PZKPCPOver qStar (fun _ => Bool) (fun n => r n + Nat.log 2 (qStar n)) q

end Cslib.Complexity.PCP
