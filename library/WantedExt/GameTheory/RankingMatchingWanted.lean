/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.DominationGraph

/-!
# The ranking-matching lemma (wanted)

For finitely many voters and candidates and a ranking profile, the target is the ranking-matching
lemma of Gkatzelis, Halpern and Shah: some candidate's domination graph
(`MathlibExt.GameTheory.SocialChoice.MetricDistortion.dominationGraph`) has a perfect matching,
and, for all nonnegative weights on the voters and on the candidates with equal totals, some
candidate admits a fractional perfect matching between voters and candidates that matches each
voter only to candidates the chosen candidate weakly defeats in that voter's ranking.
-/

public section

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortion

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)

variable {V C : Type*}

/-- **Ranking-matching lemma: some candidate has a perfectly matchable domination graph.** For a
finite type $V$ of voters, finitely many candidates $C$ (at least one) and a ranking profile
$\sigma$, giving each voter $v$ a strict total ranking $\succ_v$ of $C$, write $a \succeq_v c$ for
$a = c$ or $a \succ_v c$, and let $\mathrm{top}(v)$ be the candidate that $v$ ranks first.

1. Some candidate $a$ has a domination graph $G_\sigma(a)$ with a perfect matching, where
   $G_\sigma(a)$ is the bipartite graph on two copies of $V$ with an edge between $v$ on the left
   and $v'$ on the right exactly when $a \succeq_v \mathrm{top}(v')$.
2. For all weights $p : V \to \mathbb{R}$ and $q : C \to \mathbb{R}$, nonnegative, with
   $\sum_{v \in V} p(v) = \sum_{c \in C} q(c)$, some candidate $a$ admits a fractional perfect
   matching between the voters, with weights $p$, and the candidates, with weights $q$, in which
   each voter $v$ is matched only to candidates $c$ with $a \succeq_v c$: there are weights
   $w(v, c) \ge 0$, with $w(v, c) = 0$ unless $a \succeq_v c$, such that
   $\sum_{c \in C} w(v, c) = p(v)$ for every voter $v$ and $\sum_{v \in V} w(v, c) = q(c)$ for
   every candidate $c$.

Source: V. Gkatzelis, D. Halpern and N. Shah, *Resolving the optimal metric distortion
conjecture*, FOCS 2020 (not read; unverified), read in arXiv:2004.07447v2: the second clause is
Lemma 2, the ranking-matching lemma (Section 3, p. 6), with the $(p, q)$-domination graph and its
fractional perfect matchings of Definitions 1 and 2 (Section 3, p. 5), stated there for weights
on the voters and on the candidates that each sum to $1$; the first clause is Corollary 1
(Section 3.1, p. 9), with the integral domination graph of Definition 5 (p. 9). The source states
both for a finite set of voters and a finite set of candidates, and does not prove the second
clause for weights with a common total other than $1$. -/
theorem_wanted exists_isPerfectMatching_and_exists_fractionalPerfectMatching [Fintype V]
    [Fintype C] [Nonempty C] (σ : Profile C V) :
    (∃ a : C, ∃ M : (dominationGraph σ a).Subgraph, M.IsPerfectMatching) ∧
      ∀ (p : V → ℝ) (q : C → ℝ), (∀ v, 0 ≤ p v) → (∀ c, 0 ≤ q c) → ∑ v, p v = ∑ c, q c →
        ∃ a : C, ∃ w : V → C → ℝ, (∀ v c, 0 ≤ w v c) ∧
          (∀ v c, w v c ≠ 0 → a = c ∨ (σ v).lt a c) ∧
          (∀ v, ∑ c, w v c = p v) ∧ ∀ c, ∑ v, w v c = q c

end MathlibExt.GameTheory.SocialChoice.MetricDistortion
