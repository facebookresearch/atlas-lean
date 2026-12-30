/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.MetricDistortionVotingRules

/-!
# Metric distortion of plurality, Borda and Copeland

`plurality_borda_copeland_distortion` states the metric distortion of three voting rules with
`m` candidates: rules that always choose a plurality winner, or always a Borda winner, have
distortion at most `2 m - 1` for every number of voters, and for `m ≥ 1` some election comes
within any `ε > 0` of `2 m - 1` for some winner; rules that always choose a candidate of the
uncovered set under weak defeat, in particular Copeland winners, have distortion at most `5`, and
some election on three candidates comes within any `ε > 0` of `5` for some Copeland winner; with
two candidates every Copeland winner has the support of at least half of the voters against the
other candidate, and Copeland rules have distortion at most `3`. The statement uses
`MathlibExt.GameTheory.SocialChoice.MetricDistortion.distortion`,
`MathlibExt.GameTheory.SocialChoice.scoringScore`,
`MathlibExt.GameTheory.SocialChoice.copelandScore` and, for the uncovered set,
`MathlibExt.GameTheory.SocialChoice.MetricDistortion.weightedUncoveredSet` at `λ = 1 / 2`.

That every Copeland winner lies in this uncovered set, and both two-candidate statements, are
proved in `MathlibExt.GameTheory.SocialChoice.MetricDistortionVotingRules`.
-/

public section

namespace WantedExt.GameTheory.VotingRuleDistortionWanted

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (supporters)
open MathlibExt.GameTheory.SocialChoice.MetricDistortion
open MathlibExt.GameTheory.SocialChoice (copelandScore scoringScore winners)
open scoped ENNReal

/-- **Metric distortion of plurality, Borda and Copeland.** Consider elections with $m$
candidates and $n$ voters, where a profile gives each voter a strict total ranking of the
candidates and a pseudometric $d$ on the voters and candidates is consistent with the profile if
each voter ranks a nearer candidate above a farther one. The social cost $\mathrm{SC}(c)$ of a
candidate $c$ is the sum of its distances to the voters. A voting rule chooses one candidate
from each profile, and its metric distortion is the supremum, over profiles and consistent
pseudometrics, of the social cost of its choice divided by the least social cost of a
candidate, with $0/0 = 1$ and $x/0 = \infty$ for $x > 0$. The plurality score of a candidate is
the number of voters who rank it first; its Borda score gives it $m - 1 - k$ points for each
voter who ranks it in position $k$, counting positions from $0$; its Copeland score is the
number of candidates it beats by a strict majority minus the number of candidates that beat it
by a strict majority; and a winner of a score is a candidate of largest score. A candidate $a$
weakly defeats a candidate $b$ if at least $n/2$ voters rank $a$ above $b$, and $w$ is uncovered
if for every other candidate $z$, either $w$ weakly defeats $z$ or $w$ weakly defeats some
candidate $y$, other than $w$ and $z$, that weakly defeats $z$. The repository page states the
following.

1. Plurality has distortion exactly $2m - 1$: for every $n$, every rule that always chooses a
   plurality winner has distortion at most $2m - 1$; and for $m \ge 1$ and every
   $\varepsilon > 0$, some election (a number of voters, a profile and a consistent
   pseudometric with positive least social cost) has a plurality winner $w$ with
   $\mathrm{SC}(w) \ge (2m - 1 - \varepsilon) \min_c \mathrm{SC}(c)$.
2. The Borda count has distortion exactly $2m - 1$, in the same two senses.
3. For every $n$, every rule that always chooses an uncovered candidate has distortion at most
   $5$, and so does every rule that always chooses a Copeland winner.
4. The bound $5$ is tight for Copeland: for every $\varepsilon > 0$, some election on three
   candidates (a number of voters, a profile and a consistent pseudometric with positive least
   social cost) has a Copeland winner $w$ with
   $\mathrm{SC}(w) \ge (5 - \varepsilon) \min_c \mathrm{SC}(c)$.
5. With two candidates, every Copeland winner weakly defeats the other candidate, and every
   rule that always chooses a Copeland winner has distortion at most $3$.

Reading "exactly" and "tight" as an upper bound for every rule that chooses a winner together
with elections in which some winner comes within $\varepsilon$ of the bound is introduced here.

Source: as stated on the repository page
[Metric distortion of plurality, Borda and Copeland](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/GameTheory/social-choice/proportional-representation-and-distortion/metric-distortion-of-voting-rules/plurality-borda-copeland-distortion.md),
which credits E. Anshelevich, O. Bhardwaj, E. Elkind, J. Postl and P. Skowron, *Approximating
optimal social choice under metric preferences*, Artificial Intelligence 264 (2018); AAAI 2015
(not read; unverified). -/
public theorem_wanted plurality_borda_copeland_distortion :
    (∀ (m n : ℕ) (f : Profile (Fin m) (Fin n) → Fin m),
      (∀ σ, f σ ∈ winners (scoringScore (fun k => if k = 0 then 1 else 0) σ)) →
        distortion f ≤ ((2 * m - 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (σ : Profile (Fin m) (Fin n))
        (d : PseudoMetric (Fin n ⊕ Fin m) ℝ) (w : Fin m),
        w ∈ winners (scoringScore (fun k => if k = 0 then 1 else 0) σ) ∧ IsConsistent σ d ∧
          0 < ⨅ c, socialCost d c ∧
          (((2 * m - 1 : ℕ) : ℝ) - ε) * ⨅ c, socialCost d c ≤ socialCost d w) ∧
    (∀ (m n : ℕ) (f : Profile (Fin m) (Fin n) → Fin m),
      (∀ σ, f σ ∈ winners (scoringScore (fun k => (m : ℤ) - 1 - k) σ)) →
        distortion f ≤ ((2 * m - 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (σ : Profile (Fin m) (Fin n))
        (d : PseudoMetric (Fin n ⊕ Fin m) ℝ) (w : Fin m),
        w ∈ winners (scoringScore (fun k => (m : ℤ) - 1 - k) σ) ∧ IsConsistent σ d ∧
          0 < ⨅ c, socialCost d c ∧
          (((2 * m - 1 : ℕ) : ℝ) - ε) * ⨅ c, socialCost d c ≤ socialCost d w) ∧
    (∀ (m n : ℕ) (f : Profile (Fin m) (Fin n) → Fin m),
      (∀ σ, f σ ∈ weightedUncoveredSet σ (1 / 2)) → distortion f ≤ 5) ∧
    (∀ (m n : ℕ) (f : Profile (Fin m) (Fin n) → Fin m),
      (∀ σ, f σ ∈ winners (copelandScore σ)) → distortion f ≤ 5) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (σ : Profile (Fin 3) (Fin n))
        (d : PseudoMetric (Fin n ⊕ Fin 3) ℝ) (w : Fin 3),
        w ∈ winners (copelandScore σ) ∧ IsConsistent σ d ∧ 0 < ⨅ c, socialCost d c ∧
          (5 - ε) * ⨅ c, socialCost d c ≤ socialCost d w) ∧
    (∀ (n : ℕ) (σ : Profile (Fin 2) (Fin n)) (w z : Fin 2),
      w ∈ winners (copelandScore σ) → z ≠ w → n ≤ 2 * (supporters σ w z).card) ∧
    ∀ (n : ℕ) (f : Profile (Fin 2) (Fin n) → Fin 2),
      (∀ σ, f σ ∈ winners (copelandScore σ)) → distortion f ≤ 3

end WantedExt.GameTheory.VotingRuleDistortionWanted
