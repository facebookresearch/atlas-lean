/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.FiniteMarkovChain

/-!
# Collision probabilities for finite Markov chains
-/

public section

namespace WantedExt.Probability.MarkovWordCollisionWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteMarkovChain
open scoped Matrix

/-- **Arratia and Waterman's collision estimate.** Let $X,Y$ be independent Markov chains
on $\{0,\ldots,M\}$ with common transition matrix $P$, each with respect to its own
filtration on the same probability space. Put $Q_{ij}=P_{ij}^2$. If both chains start
at $i$, the probability of agreement at times $1,\ldots,n$ is $(Q^n\mathbf 1)_i$ for
all $n\ge 0$, with $\mathbf 1$ the all-ones vector.

If $P$ is irreducible and aperiodic (at each state the positive return times have gcd one),
the Perron root $p$ of $Q$, its complex spectral radius, is positive. There are constants
$0<c\le C$ and $C'>0$ depending only on $P$ such that the probability above lies in
$[cp^n,Cp^n]$. For any initial laws, starting times $s,t\ge 0$ and length $m\ge 1$, the
probability that the two windows agree is at most $C'p^m$. Conditional on $X_s=Y_t=i$
when this event has positive probability, the probability that the remaining letters agree
lies in $[cp^{m-1},Cp^{m-1}]$.

Source: R. Arratia and M. S. Waterman, *An Erdős–Rényi law with shifts*, Adv. Math. **55**
(1985), 13–23, Theorem 3 and equation (9), p. 18 (not read; unverified). -/
theorem_wanted markovWordCollision {M : ℕ} (P : StochasticMatrix M) :
    let Q := Matrix.of fun i j => P.prob i j ^ 2
    let p := (spectralRadius ℂ (Q.map (algebraMap ℝ ℂ))).toReal
    let regular := P.IsIrreducible ∧ ∀ i (d : ℕ),
      (∀ n : ℕ, 0 < n → 0 < P.matPow n i i → d ∣ n) → d = 1
    (regular → 0 < p) ∧
      ∃ c C C' : ℝ, 0 < c ∧ c ≤ C ∧ 0 < C' ∧
        ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X Y : ℕ → Ω → Fin (M + 1)) (ℱ 𝒢 : Filtration ℕ mΩ),
          IsFiniteMarkovChain X P ℱ μ → IsFiniteMarkovChain Y P 𝒢 μ →
          IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ →
          let agree (s t m : ℕ) := {ω | ∀ k < m, X (s + k) ω = Y (t + k) ω}
          let bounds (n : ℕ) := Set.Icc (c * p ^ n) (C * p ^ n)
          (∀ i, (∀ᵐ ω ∂μ, X 0 ω = i ∧ Y 0 ω = i) → ∀ n : ℕ,
            μ.real (agree 1 1 n) = ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i ∧
              (regular → μ.real (agree 1 1 n) ∈ bounds n)) ∧
          (regular → ∀ s t m : ℕ, 1 ≤ m →
            μ.real (agree s t m) ≤ C' * p ^ m ∧
              ∀ i, let first := {ω | X s ω = i ∧ Y t ω = i}
                μ first ≠ 0 → μ[|first].real (agree (s + 1) (t + 1) (m - 1)) ∈ bounds (m - 1))

end WantedExt.Probability.MarkovWordCollisionWanted
