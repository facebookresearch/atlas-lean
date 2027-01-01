/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.OracleClasses
public import CSLibExt.Computability.Complexity.SearchProblems
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.Oracle
public import MathlibExt.Probability.Configuration.ProductMeasure
import Mathlib.Tactic.NormNum

/-!
# Search problems relative to a random oracle

A random oracle is a uniformly random function `H` from bitstrings to booleans. A family of
search relations `R H`, one for each oracle, is an NP search problem relative to `H` when
membership of a pair `(x, w)` in `R H` is decided by a deterministic polynomial-time oracle
machine with access to `H` and every solution `w` of `x` has length polynomial in that of `x`.
Such a problem is quantumly easy when a polynomial-time quantum algorithm with superposition
access to `H` finds a solution with probability at least `2/3` on every input, and classically
hard when every probabilistic algorithm making polynomially many classical queries to `H`
succeeds with negligible probability; both probabilities are also over `H`. This module defines
the law of the random oracle and the three notions.

## Conventions

- An oracle is a function `H : List Bool → Bool`; its law `uniformOracle` is the Bernoulli
  product measure `StatMech.bernoulliProductMeasure` on `List Bool → Bool` with parameter `1/2`.
- Search relations are `Cslib.SearchProblemsWanted.SearchRel`, Boolean-valued relations on
  bitstrings; a problem is a map `R : (List Bool → Bool) → SearchRel`.
- Deterministic polynomial time relative to `H` is the oracle-machine model `evalOracle` of
  `Cslib.Complexity.Classes.NPWithOracle`, with one machine for every oracle.
- Quantum algorithms are polynomial-time generated circuits of 2-local and oracle gates, as in
  `Cslib.Complexity.Classes.BQPWithOracle`, started from `bqpInitState`; their output is a
  polynomial-time function of the measured bits of all qubits.
- Probabilistic classical algorithms are probability distributions over adaptive query algorithms
  `Cslib.Crypto.Framework.OracleComp`, with query budgets `FreeM.IsQueryBounded` and negligible
  success probabilities in the sense of `Cslib.Crypto.Framework.NegligibleAdv`.

## References

* T. Yamakawa and M. Zhandry, *Verifiable quantum advantage without structure*, FOCS (2022),
  Journal of the ACM 71(3) (2024); arXiv:2204.02063 (not read; unverified).
-/

public section

namespace Cslib.RandomOracleSearch

open MeasureTheory Cslib.Complexity.Classes Cslib.SearchProblemsWanted Cslib.Crypto.Framework
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open scoped ENNReal

/-- **Random oracle.** The law of a uniformly random function $H$ from the finite bitstrings
$\{0,1\}^*$ to the booleans: the product, over all bitstrings $y$, of the Bernoulli law giving
probability $1/2$ to each of the values true and false of $H(y)$, so that the values of $H$ at
distinct bitstrings are independent and uniform. Taking this product law as the law of a uniformly
random function is introduced here.

Source: as defined on the repository page
[Search problems relative to a random oracle](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/unstructured-verifiable-quantum-advantage/search-problems-relative-to-a-random-oracle.md),
which credits T. Yamakawa and M. Zhandry, *Verifiable quantum advantage without structure*,
FOCS (2022), Journal of the ACM 71(3) (2024); arXiv:2204.02063 (not read; unverified). -/
noncomputable def uniformOracle : Measure (List Bool → Bool) :=
  StatMech.bernoulliProductMeasure (E := List Bool) (1 / 2) (by norm_num)

-- The law of the random oracle is a probability measure.
instance instIsProbabilityMeasureUniformOracle : IsProbabilityMeasure uniformOracle := by
  rw [uniformOracle]; infer_instance

/-- **NP search problem relative to an oracle.** For functions $H$ from bitstrings to booleans, let
$R^H$ be a binary relation on bitstrings for each $H$. The family $(R^H)_H$ is an NP search problem
relative to $H$ when there are polynomials $p$ and $q$ with natural-number coefficients and
functions $\mathrm{next}$ and $\mathrm{final}$, computable in polynomial time with respect to the
canonical bitstring encodings, each taking a bitstring and a list of pairs of a bitstring and a
boolean, $\mathrm{next}$ returning a bitstring and $\mathrm{final}$ a boolean, such that for every
$H$ and all bitstrings $x$ and $w$, with $|x|$ the length of $x$, the pair $(x, w)$ is in $R^H$ if
and only if $|w| \le p(|x|)$ and the following oracle machine accepts the canonical bitstring
encoding $u$ of the pair $(x, w)$. Starting from the empty history $h$, it runs $p(|x|)$ rounds; in
each round it computes the query $y = \mathrm{next}(u, h)$, and if $|y| \le q(|x|)$ it appends the
pair $(y, H(y))$ to $h$, while otherwise it skips all remaining rounds; finally it outputs
$\mathrm{final}(u, h)$. So membership is decided in deterministic polynomial time with oracle access
to $H$, and every solution $w$ of $x$ has length at most $p(|x|)$. Requiring one oracle machine for
every $H$, with the witness bound $p$ also bounding the number of rounds, is introduced here.

Source: as defined on the repository page
[Search problems relative to a random oracle](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/unstructured-verifiable-quantum-advantage/search-problems-relative-to-a-random-oracle.md),
which credits T. Yamakawa and M. Zhandry, *Verifiable quantum advantage without structure*,
FOCS (2022), Journal of the ACM 71(3) (2024); arXiv:2204.02063 (not read; unverified). -/
def IsNPSearchProblem (R : (List Bool → Bool) → SearchRel) : Prop :=
  ∃ p q : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → Bool,
    IsPolyTime nextQ ∧ IsPolyTime final ∧
    ∀ (H : List Bool → Bool) (x w : List Bool), R H x w = true ↔
      w.length ≤ p.eval x.length ∧
        evalOracle (q.eval x.length) nextQ final H
          (MetaMathlibExt.BitstringEncoding.bitEncode (x, w)) (p.eval x.length) [] = true

-- Unfolds the unexposed definition, for the tests.
theorem isNPSearchProblem_iff {R : (List Bool → Bool) → SearchRel} :
    IsNPSearchProblem R ↔ ∃ p q : Polynomial ℕ,
      ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
      ∃ final : List Bool × List (List Bool × Bool) → Bool,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
      ∀ (H : List Bool → Bool) (x w : List Bool), R H x w = true ↔
        w.length ≤ p.eval x.length ∧
          evalOracle (q.eval x.length) nextQ final H
            (MetaMathlibExt.BitstringEncoding.bitEncode (x, w)) (p.eval x.length) [] = true := by
  rw [IsNPSearchProblem]

/-- **Quantumly easy search problem relative to a random oracle.** For functions $H$ from bitstrings
to booleans, let $R^H$ be a binary relation on bitstrings for each $H$. The family $(R^H)_H$ is
quantumly easy when there are polynomials $a$ and $s$ with natural-number coefficients, a map
sending each bitstring $x$ to a list of oracle-circuit gates and a map $D$ from bitstrings to
bitstrings, both computable in polynomial time with respect to the canonical bitstring encodings,
such that, for every bitstring $x$, with $n = |x|$ and $N = n + a(n)$: the list has at most $s(n)$
gates; each gate is well-formed on $N$ qubits, that is, either a 2-local gate on qubits $i < j < N$
whose $4 \times 4$ matrix, with entries of rational real and imaginary parts, is unitary, or an
oracle gate with query qubits $i, \dots, j - 1$ and answer qubit $j$ for some $i \le j < N$, which
replaces the amplitude of each basis index $t$ by that of the index $t$ with its digit at position
$j$ flipped if $H(t_i, \dots, t_{j-1})$ is true; and the following algorithm outputs a bitstring $w$
with $(x, w) \in R^H$ with probability at least $2/3$, the probability being over $H$, drawn from
the law of the random oracle, and over the measurement. The gates are applied in order to the state
with $x$ in the computational basis on the $n$ low-order qubits and $a(n)$ ancilla qubits in state
$0$, giving a state $\psi_H$; all $N$ qubits are measured in the computational basis, giving the
basis index $t$ with probability $|\psi_H(t)|^2$; and the algorithm outputs
$D(t_0, \dots, t_{N-1})$, with $t_k$ the binary digit of $t$ at position $k$ read as a boolean, $1$
as true. Modelling a polynomial-time quantum algorithm with superposition access to $H$ by such a
family of oracle circuits, as for bounded-error quantum polynomial time relative to an oracle, and
reading its output as a polynomial-time function of the measured digits of all qubits, is introduced
here, and so is stating the notion for every family of relations, not only for NP search problems
relative to $H$. The probability over $H$ is the lower Lebesgue integral for the law of the random
oracle, which is defined whether or not the event is measurable; reading it so is introduced here.

Source: as defined on the repository page
[Search problems relative to a random oracle](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/unstructured-verifiable-quantum-advantage/search-problems-relative-to-a-random-oracle.md),
which credits T. Yamakawa and M. Zhandry, *Verifiable quantum advantage without structure*,
FOCS (2022), Journal of the ACM 71(3) (2024); arXiv:2204.02063 (not read; unverified). -/
def IsQuantumlyEasy (R : (List Bool → Bool) → SearchRel) : Prop :=
  ∃ a s : Polynomial ℕ, ∃ gates : List Bool → List OracleCircuitGate,
    ∃ decodeOut : List Bool → List Bool,
    IsPolyTime gates ∧ IsPolyTime decodeOut ∧
    (∀ x, (gates x).length ≤ s.eval x.length) ∧
    (∀ x, ∀ g ∈ gates x, OracleCircuitGateWellFormed (x.length + a.eval x.length) g) ∧
    ∀ x : List Bool, (2 / 3 : ℝ≥0∞) ≤ ∫⁻ H, ENNReal.ofReal
      (∑ t : Fin (2 ^ (x.length + a.eval x.length)),
        if R H x (decodeOut ((List.range (x.length + a.eval x.length)).map
            fun k => decide (qBit k t.val = 1))) = true then
          (starRingEnd ℂ (applyOracleCircuit H (x.length + a.eval x.length) (gates x)
              (bqpInitState x (a.eval x.length)) t) *
            applyOracleCircuit H (x.length + a.eval x.length) (gates x)
              (bqpInitState x (a.eval x.length)) t).re
        else 0) ∂uniformOracle

-- Unfolds the unexposed definition, for the tests.
theorem isQuantumlyEasy_iff {R : (List Bool → Bool) → SearchRel} :
    IsQuantumlyEasy R ↔ ∃ a s : Polynomial ℕ, ∃ gates : List Bool → List OracleCircuitGate,
      ∃ decodeOut : List Bool → List Bool,
      IsPolyTime gates ∧ IsPolyTime decodeOut ∧
      (∀ x, (gates x).length ≤ s.eval x.length) ∧
      (∀ x, ∀ g ∈ gates x, OracleCircuitGateWellFormed (x.length + a.eval x.length) g) ∧
      ∀ x : List Bool, (2 / 3 : ℝ≥0∞) ≤ ∫⁻ H, ENNReal.ofReal
        (∑ t : Fin (2 ^ (x.length + a.eval x.length)),
          if R H x (decodeOut ((List.range (x.length + a.eval x.length)).map
              fun k => decide (qBit k t.val = 1))) = true then
            (starRingEnd ℂ (applyOracleCircuit H (x.length + a.eval x.length) (gates x)
                (bqpInitState x (a.eval x.length)) t) *
              applyOracleCircuit H (x.length + a.eval x.length) (gates x)
                (bqpInitState x (a.eval x.length)) t).re
          else 0) ∂uniformOracle := by
  rw [IsQuantumlyEasy]

/-- **Classically hard search problem relative to a random oracle.** For functions $H$ from
bitstrings to booleans, let $R^H$ be a binary relation on bitstrings for each $H$. The family
$(R^H)_H$ is classically hard when, for every polynomial $q$ with natural-number coefficients and
every probabilistic algorithm $A$ that on each input bitstring $x$ makes at most $q(|x|)$ classical
queries to $H$, there is a negligible function $\varepsilon$ such that, for every bitstring $x$, the
probability that $A$ on input $x$ outputs a bitstring $w$ with $(x, w) \in R^H$ is at most
$\varepsilon(|x|)$, the probability being over $H$, drawn from the law of the random oracle, and
over the random choices of $A$. Here $A$ assigns to each input $x$ a probability distribution on
adaptive query algorithms, each of which either stops with an output bitstring or asks the value of
$H$ at a bitstring and continues according to the answer, and every algorithm of positive
probability makes at most $q(|x|)$ queries whatever the answers; a function
$\varepsilon : \mathbb{N} \to \mathbb{R}$ is negligible when it is bounded by a function
$e : \mathbb{N} \to \mathbb{Q}$ such that for every natural number $c$ there is a natural number $M$
with $e(n) \le 1 / n^c$ for all $n \ge M$. Reading a probabilistic algorithm as a probability
distribution on deterministic adaptive query algorithms, with unrestricted local computation, is
introduced here, and so is stating the notion for every family of relations, not only for NP search
problems relative to $H$. The probability over $H$ is the lower Lebesgue integral for the law of the
random oracle, which is defined whether or not the event is measurable; reading it so is introduced
here.

Source: as defined on the repository page
[Search problems relative to a random oracle](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/unstructured-verifiable-quantum-advantage/search-problems-relative-to-a-random-oracle.md),
which credits T. Yamakawa and M. Zhandry, *Verifiable quantum advantage without structure*,
FOCS (2022), Journal of the ACM 71(3) (2024); arXiv:2204.02063 (not read; unverified). -/
def IsClassicallyHard (R : (List Bool → Bool) → SearchRel) : Prop :=
  ∀ q : Polynomial ℕ, ∀ A : List Bool → PMF (OracleComp (List Bool) Bool (List Bool)),
    (∀ x, ∀ c ∈ (A x).support, FreeM.IsQueryBounded (q.eval x.length) c) →
    ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧ ∀ x : List Bool,
      (∫⁻ H, (A x).toOuterMeasure {c | R H x (OracleComp.run H c) = true}
        ∂uniformOracle).toReal ≤ ε x.length

-- Unfolds the unexposed definition, for the tests.
theorem isClassicallyHard_iff {R : (List Bool → Bool) → SearchRel} :
    IsClassicallyHard R ↔
      ∀ q : Polynomial ℕ, ∀ A : List Bool → PMF (OracleComp (List Bool) Bool (List Bool)),
        (∀ x, ∀ c ∈ (A x).support, FreeM.IsQueryBounded (q.eval x.length) c) →
        ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧ ∀ x : List Bool,
          (∫⁻ H, (A x).toOuterMeasure {c | R H x (OracleComp.run H c) = true}
            ∂uniformOracle).toReal ≤ ε x.length := by
  rw [IsClassicallyHard]

end Cslib.RandomOracleSearch
