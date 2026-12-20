/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AverageCausalEffects
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fintype.Powerset
public import MathlibExt.Probability.Causality.CausalIdentification
public import MathlibExt.Probability.MarkovChain.FiniteJumpObservables
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

/-!
# Randomization designs for contagious outcomes

The arms can have different conditional laws of the other assignments, so the contrast need
not agree with toggling one coordinate while keeping the others fixed. For each assignment,
`FiniteJump.generator` applied to singleton indicators gives the rows of the infection rate
matrix. We sum the row of `ctmcTransition` starting from the empty set over states containing
the subject. This gives the risk for the strict endpoint too: finite exponential holding
times have no atom at a fixed follow-up time.
-/

namespace WantedExt.Biology.Epidemiology.ContagiousOutcomes

open MathlibExt.Probability.Causality (randExp)
open ProbabilityTheory (ctmcTransition)
open WantedExt.Biology.AverageCausalEffectsWanted (bernoulliWeight designExpectation)

/-- **Sign of the direct effect under contagion and randomization design.** Consider $N > 0$
clusters, each with $n_i \ge 2$ members. Everyone starts susceptible, with binary treatments
$x$ fixed at time zero. In each cluster separately, the infected set $S$ gains a susceptible
member $j$ at rate

$$
\exp(x_j\beta+\eta_{ij})\left(\alpha + \sum_{k\in S}\exp(x_k\gamma+\xi_{ik})\right).
$$

The only jumps are infections. The individual coefficients $\eta_{ij},\xi_{ij}$ and the effect
$\gamma$ on infectiousness are real. Take $\beta = 0$ (no effect on susceptibility),
$0 < p < 1$, external force $\alpha \ge 0$ and follow-up time $T \ge 0$. For each member, average
the probability of infection before $T$ over the assignments of the others conditional on that
member's treatment. The individual direct effect is the treated average minus the untreated
average. Take the mean over members for each cluster and the mean of the cluster means for the
population.

For $\alpha > 0$ and $T > 0$, the following hold at all three levels:

* Independent Bernoulli treatments of probability $p$ give zero direct effect.
* A uniform choice of $m_i = \lfloor p n_i \rfloor$ treated members in each cluster, with
  $1 \le m_i < n_i$ for every cluster, gives sign $-\operatorname{sign}(\gamma)$.
* Treating the whole cluster with probability $p$ and none otherwise gives sign
  $\operatorname{sign}(\gamma)$.

If $\alpha = 0$ or $T = 0$, the infection probability is zero under every assignment and all
three designs give zero direct effects, with the same block size restrictions. The cluster
size bound excludes singletons, which have no other member to transmit infection to the subject.

Source: [D. J. Eck, O. Morozova and F. W. Crawford, *Randomization for the susceptibility effect
of an infectious disease intervention* (arXiv:1808.05593, Definitions 1–3, Propositions 1–3 and
Corollaries 1–3)][eck2018randomization] (not read; unverified). -/
theorem_wanted directEffect_sign {N : ℕ} (hN : 0 < N) (n : Fin N → ℕ) (hn : ∀ i, 2 ≤ n i)
    (η ξ : (i : Fin N) → Fin (n i) → ℝ) (α β γ T p : ℝ)
    (hα : 0 ≤ α) (hβ : β = 0) (hT : 0 ≤ T) (hp : 0 < p ∧ p < 1) :
    let rate (i : Fin N) (x : Fin (n i) → Bool) (S : Finset (Fin (n i))) (j : Fin (n i)) :=
      if j ∈ S then 0 else
        Real.exp ((if x j then β else 0) + η i j) *
          (α + ∑ k ∈ S, Real.exp ((if x k then γ else 0) + ξ i k))
    let Q (i : Fin N) (x : Fin (n i) → Bool) : Matrix (Finset (Fin (n i))) (Finset (Fin (n i))) ℝ :=
      fun S U => FiniteJump.generator (rate i x) (fun s j => insert j s) (Pi.single U 1) S
    let risk (i : Fin N) (j : Fin (n i)) (x : Fin (n i) → Bool) :=
      ∑ S : Finset (Fin (n i)) with j ∈ S, ctmcTransition (Q i x) T ∅ S
    let allEffects (E : (i : Fin N) → ((Fin (n i) → Bool) → ℝ) → ℝ) (P : ℝ → Prop) :=
      let arm (i : Fin N) (j : Fin (n i)) (b : Bool) :=
        E i (fun x => if x j = b then risk i j x else 0) / E i (fun x => if x j = b then 1 else 0)
      let de (i : Fin N) (j : Fin (n i)) := arm i j true - arm i j false
      let mean (i : Fin N) := (∑ j, de i j) / (n i : ℝ)
      (∀ i j, P (de i j)) ∧ (∀ i, P (mean i)) ∧ P ((∑ i, mean i) / (N : ℝ))
    let bernoulli (i : Fin N) := designExpectation (n := n i) (bernoulliWeight fun _ => p)
    let m (i : Fin N) := ⌊p * (n i : ℝ)⌋₊
    let block (i : Fin N) (f : (Fin (n i) → Bool) → ℝ) :=
      randExp (m i) fun S : Finset (Fin (n i)) => f fun k => decide (k ∈ S)
    let cluster (i : Fin N) (f : (Fin (n i) → Bool) → ℝ) :=
      p * f (fun _ => true) + (1 - p) * f (fun _ => false)
    let σ := if 0 < α ∧ 0 < T then Real.sign γ else 0
    ((α = 0 ∨ T = 0) → ∀ i j x, risk i j x = 0) ∧
      allEffects bernoulli (· = 0) ∧
      ((∀ i, 1 ≤ m i ∧ m i < n i) → allEffects block (fun d => Real.sign d = -σ)) ∧
      allEffects cluster (fun d => Real.sign d = σ)

end WantedExt.Biology.Epidemiology.ContagiousOutcomes
