/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.ProbabilisticOracleProgram
public import Mathlib.Algebra.Order.BigOperators.Expect
import CSLibExt.Privacy.HypothesisTesting

/-!
# Fixing the private coins of a probabilistic oracle program

A program in coin form draws its private coins once, uniformly from a nonempty finite set `Ω`,
and then runs the oracle program `A ω` for the coins `ω` it drew, which makes no further private
draws. Run it once against a stateful probabilistic handler, from an initial state drawn from a
law `μ₀`, and consider the probability that the pair of output and final state lies in an event
`E`. `runProbabilisticOracle_coin_fixing` shows that this probability is the average over `ω` of
the same probability for `A ω`, and that some `ω` does at least as well as the randomized
program. The probabilities are real numbers, so that the average is Mathlib's `Finset.expect`.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  8 January 2007 (§16.2, p. 16.9, the averaging principle; Appendix A.3.2, Lemma A.7,
  p. A.6)][arora2007complexity]
-/

public section

namespace Cslib.Crypto.Framework

universe u v w

open Cslib.Probability.PMF
open scoped BigOperators

variable {P : PFunctor.{u, u}} {σ : Type v} {X : Type w} {Ω : Type u}

/-- **Coin fixing for a probabilistic oracle program.**

Let $P$ be an oracle interface: a set of queries and, for each query $q$, a set of answers to
$q$. Let $S$ be a set of states, $X$ a set of outputs, and $\Omega$ a nonempty finite set of coin
values with $|\Omega|$ elements. Let $h$ be a handler that assigns to each state $s \in S$ and
query $q$ a probability mass function $h(s, q)$ on pairs of an answer to $q$ and a next state.
Let $\mu_0$ be a probability mass function on $S$, and let $E$ be a set of pairs of an output in
$X$ and a state in $S$.

For each $\omega \in \Omega$, let $A_\omega$ be an oracle program over $P$ with outputs in $X$
that makes no private draws: a well-founded tree whose leaves return an output in $X$ and whose
inner nodes ask a query $q$ and continue with a subtree for each answer to $q$. Let $A$ be the
program that makes one private draw, of a coin value $\omega$ uniformly distributed on $\Omega$,
and then runs $A_\omega$. For a program $B$, let $\Pr[E \text{ with } B]$ be the probability
that the pair of the output and the final state lies in $E$ in the following experiment: draw an
initial state from $\mu_0$, then run $B$ once from it, where each query is answered by drawing an
answer and a next state from $h$ at the current state, and a private draw leaves the state
unchanged.

Then there is $\omega \in \Omega$ with $\Pr[E \text{ with } A_\omega] \ge \Pr[E \text{ with } A]$,
and the following identity holds:

$$\Pr[E \text{ with } A] = \frac{1}{|\Omega|} \sum_{\omega \in \Omega}
\Pr[E \text{ with } A_\omega].$$

Source: derived here, after [S. Arora and B. Barak, *Computational Complexity: A Modern
Approach*, web draft of 8 January 2007 (§16.2, p. 16.9, the averaging principle; Appendix A.3.2,
Lemma A.7, p. A.6)][arora2007complexity]. At §16.2 the source states the averaging principle for
an event determined by two independent random quantities; the existence claim above is its case
for one run of the program, with the coin value as the first quantity and the rest of the run's
randomness as the second. -/
theorem runProbabilisticOracle_coin_fixing [Fintype Ω] [Nonempty Ω] (A : Ω → P.FreeM X)
    (h : (s : σ) → (q : P.A) → PMF (P.B q × σ)) (μ₀ : PMF σ) (E : Set (X × σ)) :
    let pr : (WithSample (coinFam (uniformOfFintype Ω)) P).FreeM X → ℝ :=
      fun c => ((μ₀.bind (runProbabilisticOracle h c)).toOuterMeasure E).toReal
    (∃ ω, pr (sampleThen PUnit.unit fun ω' => embed (A ω')) ≤ pr (embed (A ω))) ∧
      pr (sampleThen PUnit.unit fun ω => embed (A ω)) = 𝔼 ω, pr (embed (A ω)) := by
  intro pr
  have havg : pr (sampleThen PUnit.unit fun ω => embed (A ω)) = 𝔼 ω, pr (embed (A ω)) := by
    change ((μ₀.bind fun s => (uniformOfFintype Ω).bind fun ω =>
        runProbabilisticOracle h (embed (A ω)) s).toOuterMeasure E).toReal = _
    rw [PMF.bind_comm, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (CSLibExt.Privacy.HypothesisTesting.toOuterMeasure_ne_top _ _ E),
      Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div]
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty havg.le
  exact ⟨⟨ω, hω⟩, havg⟩

end Cslib.Crypto.Framework
