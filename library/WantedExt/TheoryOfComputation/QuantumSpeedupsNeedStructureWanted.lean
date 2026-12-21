/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Quantum.QueryModel
public import CSLibExt.Complexity.ShallowLeafFourierCorrelation
public import CSLibExt.Computability.Complexity.OracleClasses
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.NormNum

/-!
# Quantum speedups need structure under the Aaronson-Ambainis conjecture

The statement assumes the Aaronson-Ambainis conjecture: its hypothesis `hAA` is the statement of
the wanted theorem `Cslib.AaronsonAmbainisWanted.aaronson_ambainis_influence_conjecture`, written
out with the public Boolean-cube definitions of `MathlibExt.Analysis.Fourier.BooleanCubeInfluence`
(`BooleanCube.BoolCube`, `BooleanCube.MultilinearDegreeLE`, `BooleanCube.boolVariance` and
`BooleanCube.boolInfluence`). It then concludes two things.

* Every `T`-query quantum algorithm on an `N`-bit input (`Cslib.QueryModel.QueryAlgorithm`, run
  with the bit oracle `Cslib.QueryModel.bitOracle`) has its acceptance probability approximated
  within `ε`, on all but a `δ` fraction of the inputs, by a decision tree with real leaf labels
  (`StatMech.OSSS.DecisionTree.readLeaf`) of depth polynomial in `T`, `1/ε` and `1/δ`.
* If `P = P^{#P}` (`PWithSharpP`), then `BQP^O ⊆ AvgP^O` (`BQPWithOracle`, `AvgPWithOracle`) for
  almost every oracle `O`, under the product of fair coins on the bitstrings, the law of the
  random oracle of `Cslib.BennettGillWanted.bennett_gill`.

Source: Scott Aaronson, Andris Ambainis, "The need for structure in quantum speedups", Theory of
Computing 10 (2014); arXiv:0911.0996.
-/

@[expose] public section

namespace Cslib.QuantumSpeedupsNeedStructureWanted

open MeasureTheory Cslib.QueryModel Cslib.Complexity.Classes StatMech.OSSS

/-- **Quantum speedups need structure under the Aaronson-Ambainis conjecture.** Assume the
Aaronson-Ambainis conjecture, in the following form: there are real $c, C > 0$ such that for
all $d \ge 1$ and $n \ge 1$, every $p : \{-1, 1\}^n \to [0, 1]$ whose Fourier coefficients
vanish on all sets of more than $d$ coordinates has a coordinate $i$ with
$c \, (\mathrm{Var}[p] / d)^C \le \mathrm{Inf}_i[p] =
\mathbb{E}_x\big[\big((p(x) - p(x^{\oplus i})) / 2\big)^2\big]$, where $x^{\oplus i}$ is $x$
with coordinate $i$ flipped and the expectation and the variance are uniform over the cube.
Then the following two statements hold.

1. There are natural numbers $K$ and $k$ such that for all natural numbers $N$ and $T$, every
   finite workspace $W$, every $T$-query algorithm $Q$ on the register
   $(\{0, \dots, N - 1\} \times \{0, 1\}) \times W$, whose queries are to the bit oracle
   $|(i, b), w\rangle \mapsto |(i, b \oplus x_i), w\rangle$ of the input
   $x \in \{0, 1\}^N$, and all real $\varepsilon, \delta > 0$, there is a decision tree $t$ on
   the coordinates $0, \dots, N - 1$ with a real number at each leaf, of depth at most
   $K (T + 1/\varepsilon + 1/\delta + 1)^k$, such that $|t(x) - p_Q(x)| \le \varepsilon$ for
   all but at most $\delta \, 2^N$ of the $2^N$ inputs $x$. Here $t(x)$ is the number at the
   leaf that $x$ reaches and $p_Q(x)$ is the probability that $Q$, run with the bit oracle of
   $x$, outputs true. For $N = 0$ the register is empty, so there is no such algorithm.
2. If $\mathrm{P} = \mathrm{P}^{\#\mathrm{P}}$, polynomial time with a $\#\mathrm{P}$ oracle,
   then for almost every oracle $O : \{0, 1\}^* \to \{0, 1\}$ with respect to
   the product, over all bitstrings $y$, of the fair coin measure on the value $O(y)$,
   $\mathrm{BQP}^O \subseteq \mathrm{AvgP}^O$: every decision problem decided with bounded
   error by polynomial-time uniform quantum circuits of 2-local gates, with entries of rational
   real and imaginary parts, and oracle gates $|y, b\rangle \mapsto |y, b \oplus O(y)\rangle$
   agrees with some decision problem of $\mathrm{P}^O$ on all but a fraction of the bitstrings of
   each length $n$ that tends to $0$ as $n \to \infty$.

Source: Scott Aaronson, Andris Ambainis, "The need for structure in quantum speedups", Theory of
Computing 10 (2014), article 6, published version: Theorem 1.8 (i) and (iii), p. 139, proved as
Theorems 3.3 (p. 153) and 3.5 (p. 155). The hypothesis is a form of the source's Conjecture 1.7
(p. 139), statement 1 is a precise form of its Conjecture 1.5 (p. 136), and $\mathrm{AvgP}$ is
defined in its Section 1.1 (p. 137). Also arXiv:0911.0996. -/
public theorem_wanted quantum_speedups_need_structure
    (hAA : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d : ℕ), 1 ≤ d →
        ∀ (n : ℕ), 0 < n →
          ∀ (p : BooleanCube.BoolCube n → ℝ),
            (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) →
            BooleanCube.MultilinearDegreeLE n p d →
            ∃ i : Fin n, c * Real.rpow (BooleanCube.boolVariance p / (d : ℝ)) C ≤
              BooleanCube.boolInfluence p i) :
    (∃ K k : ℕ, ∀ (N T : ℕ) (W : Type) [Fintype W] [DecidableEq W]
        (Q : QueryAlgorithm ((Fin N × Bool) × W) T) (ε δ : ℝ), 0 < ε → 0 < δ →
        ∃ (t : DecisionTree (Fin N)) (v : t.RealLeafLabels),
          (t.depth : ℝ) ≤ K * ((T : ℝ) + 1 / ε + 1 / δ + 1) ^ k ∧
          (Set.ncard {x : Fin N → Bool |
            ε < |t.readLeaf v x - Q.outputProb (bitOracle x) true|} : ℝ) ≤ δ * 2 ^ N) ∧
      (MetaMathlibExt.ComplexityTheory.P = PWithSharpP →
        ∀ᵐ O ∂(Measure.infinitePi fun _ : List Bool =>
            ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩),
          BQPWithOracle O ⊆ AvgPWithOracle O)

end Cslib.QuantumSpeedupsNeedStructureWanted
