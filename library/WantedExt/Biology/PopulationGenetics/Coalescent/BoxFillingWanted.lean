/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.BoxFilling
public import MathlibExt.Probability.BranchingProcess.GaltonWatson

/-!
# Box-filling coalescence: the law of the boxes and their branching genealogy

Grosjean and Huillet show that in the box-filling coalescence process the box sizes of each step
are independent and identically distributed, with generating function the composition of the
coalescing mechanisms in the order of the steps (Proposition 1), and that the ancestral tree of a
box of size `j` at a terminal step `N` is a time-inhomogeneous Bienaymé–Galton–Watson tree, with
the mechanisms in the reverse order, conditioned to have `j` individuals at generation `N`
(Theorem 2). The process, its random model `IsBoxFillingModel` and the ancestral trees are those
of `Domains.Biology.PopulationGenetics.Coalescent.BoxFilling`; the Bienaymé–Galton–Watson
genealogies `bgwTree` and the compositions `stepComp` are those of
`MathlibExt.Probability.BranchingProcess.InhomogeneousGaltonWatsonTree`.

## References

* [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
  (Section 2)][grosjean2017coalescence]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace WantedExt.Biology.PopulationGenetics.Coalescent.BoxFillingWanted

open Domains.Biology.PopulationGenetics.Coalescent.BoxFilling MathlibExt.Probability
open MathlibExt.Probability.FellerGenealogy MathlibExt.Probability.InhomogeneousGaltonWatsonTree

/-- **The box sizes are i.i.d., with the composed generating function.** Let $(\Omega, P)$ be a
measurable space with a measure, let $\nu_1, \nu_2, \dots$ be laws on $\mathbb N$ with generating
functions $f_1, f_2, \dots$ and means $m_1, m_2, \dots \in [0, \infty]$, and let random group
sizes $M_{n+1}(i)$, for $n, i \ge 0$, be measurable, independent over all pairs $(n, i)$, with
$M_{n+1}(i)$ of law $\nu_{n+1}$ (`IsBoxFillingModel`). Let $K^*_n(i)$ be the size of box $i$ at
step $n$ of the box-filling coalescence process they drive (`boxSize`). Then for every step $n$:

* the box sizes $K^*_n(0), K^*_n(1), \dots$ are independent and identically distributed;
* $K^*_{n+1}(0)$ has the law of the sum of $L$ independent copies of $K^*_n(0)$, where $L$ has
  law $\nu_{n+1}$ and is independent of them;
* $\mathbb E\, z^{K^*_n(i)} = f_n(f_{n-1}(\cdots f_1(z)))$ for every box $i$ and $|z| \le 1$;
* $\mathbb P(K^*_n(i) = 0) = f_n(f_{n-1}(\cdots f_1(0)))$ for every box $i$;
* $\mathbb E\, K^*_n(i) = \prod_{k=1}^n m_k$ for every box $i$.

The source assumes $0 < f_n(0) < 1$ for every $n$ and states the formula for the mean box size
when the means are finite; it does not state the result without these assumptions.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.1, Proposition 1, Eqs. (2) and (3), and the formulas for $\mathbb P(K^*_n = 0)$ and
$\mathbb E K^*_N$ that follow it)][grosjean2017coalescence]. -/
theorem_wanted boxSize_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : ℕ → PMF ℕ}
    {M : ℕ → ℕ → Ω → ℕ} (hM : IsBoxFillingModel P ν M) (n : ℕ) :
    iIndepFun (fun i ω => boxSize (fun k l => M k l ω) n i) P ∧
    (∀ i, P.map (fun ω => boxSize (fun k l => M k l ω) n i) =
      P.map (fun ω => boxSize (fun k l => M k l ω) n 0)) ∧
    P.map (fun ω => boxSize (fun k l => M k l ω) (n + 1) 0) =
      (ν (n + 1)).toMeasure.bind
        (Measure.convPow (P.map (fun ω => boxSize (fun k l => M k l ω) n 0))) ∧
    (∀ i, ∀ z : ℝ, |z| ≤ 1 → pgf (fun ω => boxSize (fun k l => M k l ω) n i) P z =
      stepComp (fun k => pgf id (ν k).toMeasure) n z) ∧
    (∀ i, P.real {ω | boxSize (fun k l => M k l ω) n i = 0} =
      stepComp (fun k => pgf id (ν k).toMeasure) n 0) ∧
    ∀ i, ∫⁻ ω, (boxSize (fun k l => M k l ω) n i : ℝ≥0∞) ∂P =
      ∏ k ∈ Icc 1 n, GaltonWatson.mean (ν k).toMeasure

/-- **The genealogy of a box is a conditioned Bienaymé–Galton–Watson tree.** Let $(\Omega, P)$ be
a measurable space with a measure, let $\nu_1, \nu_2, \dots$ be laws on $\mathbb N$ with
generating functions $f_1, f_2, \dots$, and let random group sizes $M_{n+1}(i)$, for
$n, i \ge 0$, be measurable, independent over all pairs $(n, i)$, with $M_{n+1}(i)$ of law
$\nu_{n+1}$ (`IsBoxFillingModel`). Let $K^*_n(i)$ be the size of box $i$ at step $n$ of the
box-filling coalescence process they drive (`boxSize`). Fix a terminal step $N$, a box $i$ and a
size $j$. Then:

* conditionally on the event $K^*_N(i) = j$, the ancestral tree of box $i$ at step $N$
  (`ancestralTree`, read backward to step $0$) has the law (`bgwTree`) of the genealogy up to
  generation $N$ of a Bienaymé–Galton–Watson process in varying environment started from one
  individual, whose individuals of generation $d - 1$ have offspring law $g_d = \nu_{N+1-d}$ (so
  $g_1 = \nu_N, \dots, g_N = \nu_1$), conditioned to have $j$ individuals at generation $N$;
* the number $K_d$ of individuals at generation $d \le N$ of that process, unconditioned, has
  generating function $\mathbb E\, z^{K_d} = f_N(f_{N-1}(\cdots f_{N-d+1}(z)))$ for $|z| \le 1$.

The first item is an equality of conditional measures for every $j$, with Mathlib's convention
that conditioning on an event of probability zero gives the zero measure: when
$P(K^*_N(i) = j) = 0$ it says that both sides are the zero measure, and when
$P(K^*_N(i) = j) > 0$ it says that the conditional law of the ancestral tree is the conditioned
genealogy law.

The source states Theorem 2 for $N > 1$ and assumes $0 < f_n(0) < 1$ for every $n$; it does not
state the result for $N \le 1$ or without that assumption.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.2, the process before Eq. (4), Definition 3, Eq. (5), and
Theorem 2)][grosjean2017coalescence]. -/
theorem_wanted ancestralTree_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : ℕ → PMF ℕ} {M : ℕ → ℕ → Ω → ℕ} (hM : IsBoxFillingModel P ν M) (N i j : ℕ) :
    (cond P {ω | boxSize (fun k l => M k l ω) N i = j}).map
        (fun ω => ancestralTree (fun k l => M k l ω) N i) =
      cond (bgwTree (fun d => (ν (N + 1 - d)).toMeasure) N) {t | t.width N = j} ∧
    ∀ d ≤ N, ∀ z : ℝ, |z| ≤ 1 →
      pgf (fun t : CutForest => t.width d) (bgwTree (fun e => (ν (N + 1 - e)).toMeasure) N) z =
        stepComp (fun k => pgf id (ν (N - d + k)).toMeasure) d z

end WantedExt.Biology.PopulationGenetics.Coalescent.BoxFillingWanted
