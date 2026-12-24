/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.MarkovBranchingTreeShapes
public import Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
public import WantedExt.Biology.YuleExternalBranchesWanted

/-!
# Markov branching models of tree shapes: wanted statements

The ERM model is Markov branching with uniform splitting laws, Aldous' beta-splitting model has an
explicit product formula and contains the PDA model at `β = -3/2`, and the splitting laws of every
sampling-consistent Markov branching model come from a symmetric measure on `[0, 1]` (Theorem 1.4.11
of Lambert's notes, whose Remark 1.4.13 credits a more general version to Haas, Miermont, Pitman and
Winkel (not read; unverified)). The models are those of
`Domains.Biology.Phylogenetics.MarkovBranchingTreeShapes`.

A Yule tree stopped at `n` tips has the ranked shape of a uniform ranked labelled tree and, with
its ranks forgotten, the shape law of the ERM model; a Kingman coalescent tree has, with its
labels forgotten, the ranked shape law of a Yule tree (Lambert's Propositions 1.3.5 and 1.3.6)
(not read; unverified).
Both trees are given by their sequences of events: the Yule tree by its split history
(`SplitHistory` of `WantedExt.Biology.SpeciationCountsWanted`, the position of the particle that
splits at each split), uniform under the Yule probability `yuleProb` of
`WantedExt.Biology.YuleExternalBranchesWanted`, and the Kingman tree by its ranked labelled
history, with the random-joining law `randomJoining` of
`Domains.Biology.PopulationGenetics.Coalescent.Topology` (each coalescence merging a pair chosen
uniformly among the lineages present). The processes in continuous time are not formalized.
Ranked tree shapes are `RankedTreeShape` of `Domains.Biology.PopulationGenetics.Coalescent.FMatrix`
and unranked unlabelled shapes `Shape` of `MathlibExt.Combinatorics.Enumerative.HortonPruning`.

## References

* [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Sections 1.3 and 1.4)
  (not read; unverified)][lambert2016probabilistic].
-/

public section

namespace WantedExt.Biology.Phylogenetics.MarkovBranchingTreeShapesWanted

open MeasureTheory
open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Combinatorics.Horton
open Domains.Biology.Phylogenetics.MarkovBranchingTreeShapes
open Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
open WantedExt.Biology.SpeciationCountsWanted (SplitHistory)
open WantedExt.Biology.YuleExternalBranchesWanted (yuleProb yuleShape toRankedHistory)

/-- **The ERM model is Markov branching.** The laws of uniform ranked labelled trees with their
rankings forgotten form a Markov branching model whose splitting laws are uniform:
$q^{\rm erm}_n(i) = 1 / (n - 1)$ for $1 \le i \le n - 1$.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Theorem 1.4.4, after
Harding, Slowinski and Brown) (not read; unverified)][lambert2016probabilistic]. -/
theorem_wanted isMarkovBranching_ermLaw : IsMarkovBranching ermLaw ermSplit

/-- **The law of Aldous' beta-splitting model.** Let $\beta > -2$ and let $P$ be a Markov
branching model whose splitting laws are the beta-splitting laws $q^\beta$. Then for every
nonempty finite label set $X$, with $n = |X|$, every tree $\tau$ with tips labelled by $X$ has

$$P(\tau) = \frac{\Gamma(\beta + 2)^n\, 2^{n-1}}{\Gamma(\beta + n + 1)} \prod_v
\frac{\Gamma(\beta + \lambda(v) + 1)}{\Gamma(\lambda(v) + 1)\, a_{\lambda(v)}(\beta)},$$

the product running over the internal vertices $v$ of $\tau$, with $\lambda(v)$ the number of
tips descending from $v$ and $a_m(\beta)$ the normalizing constants (`aldousNorm`).

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Proposition 1.4.8, Eq.
(1.7)) (not read; unverified)][lambert2016probabilistic]. -/
theorem_wanted markovBranching_betaSplit_apply {β : ℝ} (hβ : -2 < β)
    {P : (X : Finset ℕ) → RootedBinaryTree X → ℝ} (hP : IsMarkovBranching P (betaSplit β))
    {X : Finset ℕ} (τ : RootedBinaryTree X) :
    P X τ = Real.Gamma (β + 2) ^ X.card * 2 ^ (X.card - 1) / Real.Gamma (β + X.card + 1) *
      vertexProd (fun m => Real.Gamma (β + m + 1) / (Real.Gamma (m + 1) * aldousNorm β m)) τ

/-- **The beta-splitting laws at $\beta = -3/2$ are the PDA laws.** For $n \ge 2$ and
$1 \le i \le n - 1$, $q^{-3/2}_n(i) = \frac12 \binom ni \frac{t_i\, t_{n-i}}{t_n}$, where
$t_n = (2n - 3)!!$.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Section 1.4.2, the case
$\beta = -3/2$) (not read; unverified)][lambert2016probabilistic]. -/
theorem_wanted betaSplit_neg_three_halves {n : ℕ} (hn : 2 ≤ n) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (n - 1)) : betaSplit (-3 / 2) n i = pdaSplit n i

/-- **Splitting laws of sampling-consistent Markov branching models.** Let $P$ be a Markov
branching model with splitting laws $(q_n)$ that is sampling consistent. Then there is a measure
$\mu$ on $[0, 1]$, invariant under $x \mapsto 1 - x$, with
$\int_{(0,1)} x(1 - x)\, \mu(dx) < \infty$, such that for all $n \ge 2$ and
$1 \le i \le n - 1$

$$q_n(i) = \alpha_n^{-1} \Bigl\{\binom ni \int_{(0,1)} x^i (1 - x)^{n-i}\, \mu(dx)
+ n\,\mu(\{0\})\, \mathbf 1_{i = 1} + n\,\mu(\{1\})\, \mathbf 1_{i = n - 1}\Bigr\},$$

where $\alpha_n = \int_{(0,1)} \bigl(1 - x^n - (1 - x)^n\bigr)\, \mu(dx) + n\,\mu(\{0, 1\})$. The
quotient is computed in $[0, \infty]$ and converted to a real number.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Theorem 1.4.11, Eq. (1.8);
Remark 1.4.13 credits a more general version to Haas, Miermont, Pitman and Winkel)
(not read; unverified)][lambert2016probabilistic]. -/
theorem_wanted isSamplingConsistent_splitting_eq
    {P : (X : Finset ℕ) → RootedBinaryTree X → ℝ} {q : ℕ → ℕ → ℝ}
    (hP : IsMarkovBranching P q) (hS : IsSamplingConsistent P) :
    ∃ μ : Measure unitInterval, μ.map unitInterval.symm = μ ∧
      ∫⁻ x in Set.Ioo 0 1, ENNReal.ofReal ((x : ℝ) * (1 - x)) ∂μ < ⊤ ∧
      ∀ n, 2 ≤ n → ∀ i ∈ Finset.Icc 1 (n - 1),
        q n i = ((n.choose i *
            ∫⁻ x in Set.Ioo 0 1, ENNReal.ofReal ((x : ℝ) ^ i * (1 - x) ^ (n - i)) ∂μ +
            (if i = 1 then n * μ {0} else 0) + (if i = n - 1 then n * μ {1} else 0)) /
          (∫⁻ x in Set.Ioo 0 1, ENNReal.ofReal (1 - (x : ℝ) ^ n - (1 - x) ^ n) ∂μ +
            n * μ {0, 1})).toReal

/-! ### Yule and Kingman trees -/

open scoped Classical in
/-- **The Yule tree has the ERM shape law.** Let $n = m + 1 \ge 1$. The Yule tree stopped at $n$
tips is given by its split history (`SplitHistory n`: at each split, the position, among the
particles present, of the particle that splits), which is uniform under the Yule probability
`yuleProb`, every particle splitting at the same rate.

1. Its ranked tree shape (`yuleShape`: the tips unlabelled and the internal vertices ranked in the
   order of the splits) has the law of the ranked tree shape of a uniform ranked labelled tree: for
   every ranked tree shape $t$ with $n$ tips (`RankedTreeShape`), the Yule probability that the
   ranked shape is $t$ equals the proportion of ranked labelled histories (`RankedHistory`) whose
   ranked tree shape (`RankedHistory.rankedTreeShape`) is $t$.
2. With its ranks also forgotten, its shape (`kingmanShape` of its ranked labelled history
   `toRankedHistory`) has the law of the ERM model (`ermLaw`, on the labels $1, \dots, n$) with
   its labels forgotten: for every unlabelled tree shape $s$ (`Shape`), the Yule probability that
   the shape is $s$ equals the total ERM mass of the labelled trees whose unlabelled shape
   (`unlabelledShape`) is $s$.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Definition 1.3.1; Section
1.3.2, the Yule tree shape, Proposition 1.3.5) (not read; unverified)][lambert2016probabilistic],
stated there for $n \ge 2$. -/
theorem_wanted yule_shape_law (m : ℕ) :
    (∀ t : RankedTreeShape (m + 1) 1,
      yuleProb (m + 1) (fun h => yuleShape m h = t) =
        (ProbabilityTheory.uniformOn Set.univ
          {h : RankedHistory (m + 1) | RankedHistory.rankedTreeShape h = t}).toReal) ∧
    ∀ s : Shape,
      yuleProb (m + 1) (fun h => kingmanShape (toRankedHistory (m + 1) h) = s) =
        ∑' τ : RootedBinaryTree (Finset.Icc 1 (m + 1)),
          {τ | unlabelledShape τ = s}.indicator (ermLaw (Finset.Icc 1 (m + 1))) τ

open scoped Classical in
/-- **The Kingman tree with its labels forgotten is a Yule tree.** Let $n = m + 1 \ge 1$. The
Kingman coalescent tree of $n$ labelled particles is uniform on ranked labelled trees: its ranked
labelled history has the random-joining law (`randomJoining`, each coalescence merging a pair
chosen uniformly among the lineages present, all pairs merging at the same rate), under which
every ranked labelled history has the same probability (`randomJoining_singleton`). With its
labels forgotten, the Kingman tree has the law of the ranked tree shape of the Yule tree stopped
at $n$ tips: for every ranked tree shape $t$ with $n$ tips (`RankedTreeShape`), the probability
that the Kingman tree's ranked shape (`RankedHistory.rankedTreeShape`) is $t$ equals the Yule
probability (`yuleProb`) that the Yule tree's ranked shape (`yuleShape`) is $t$.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Section 1.3.2, the Kingman
tree shape, Proposition 1.3.6) (not read; unverified)][lambert2016probabilistic], stated there for
$n \ge 2$. -/
theorem_wanted kingman_rankedTreeShape_law (m : ℕ) (t : RankedTreeShape (m + 1) 1) :
    (randomJoining (m + 1) {h | RankedHistory.rankedTreeShape h = t}).toReal =
      yuleProb (m + 1) (fun h => yuleShape m h = t)

end WantedExt.Biology.Phylogenetics.MarkovBranchingTreeShapesWanted
