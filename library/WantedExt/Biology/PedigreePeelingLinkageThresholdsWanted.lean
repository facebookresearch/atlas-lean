/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.PedigreePeeling
public import MathlibExt.Probability.OrnsteinUhlenbeck
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Pedigree peeling and genome-wide linkage thresholds

Formal target statements for two results of statistical genetics, each given as the claim of
its sources followed by the statement to prove:

1. **Elston–Stewart exact pedigree likelihood peeling (1971), with the Cannings–Thompson–Skolnick
   generalization (1978):** these works compute the likelihood
   $L = \sum_{g} \prod_{i \in F} P(g_i) \prod_{i \notin F} P(g_i \mid g_{f(i)}, g_{m(i)})
   \prod_i P(y_i \mid g_i)$ of a pedigree of $n$ individuals with $G$ genotypes each, a sum of
   $G^n$ terms, by peeling; the statement to prove bounds the cost by $O(n G^3)$ additions and
   multiplications when the pedigree has no loops, and by $O(n G^{k+1})$ when the individuals are
   peeled in an order whose cutsets have at most $k$ members.
2. **Lander–Kruglyak genome-wide linkage threshold (1995):** Lander and Kruglyak approximate the
   probability that a linkage score reaches $T$ somewhere in the genome by
   $(C + 2\rho G T^2)\,\bar\Phi(T)$; the statement to prove reads this as an asymptotic
   equivalence as $T \to \infty$ for a score that is a stationary Ornstein–Uhlenbeck process with
   correlation $e^{-2\rho\Delta}$ on each of $C$ independent chromosomes of total genetic
   length $G$.

The pedigree likelihood, the straight-line programs that measure arithmetic cost, the marriage
and moral graphs and the peeling cutsets are defined in
`Domains.Biology.StatisticalGenetics.PedigreePeeling`. A program computes the likelihood when its
output equals the likelihood for every real assignment of the parameters, so the program depends
only on the pedigree, the genotype set and the peeling order, never on the parameter values.

The Ornstein–Uhlenbeck model of the score is a hypothesis of the second statement; the
multipoint score process that it models is not formalized here.

## References

* R. C. Elston and J. Stewart, *A general model for the genetic analysis of pedigree data*,
  Human Heredity 21 (1971), 523–542 (not read; unverified).
* C. Cannings, E. A. Thompson and M. H. Skolnick, *Probability functions on complex pedigrees*,
  Advances in Applied Probability 10 (1978), 26–61 (not read; unverified).
* S. L. Lauritzen and N. A. Sheehan, *Graphical models for genetic analyses*, Statistical
  Science 18 (2003), 489–514.
* M. Fishelson and D. Geiger, *Exact genetic linkage computations for general pedigrees*,
  Bioinformatics 18 (2002), Suppl. 1, S189–S198.
* E. S. Lander and L. Kruglyak, *Genetic dissection of complex traits: guidelines for
  interpreting and reporting linkage results*, Nature Genetics 11 (1995), 241–247.
* E. S. Lander and D. Botstein, *Mapping Mendelian factors underlying quantitative traits using
  RFLP linkage maps*, Genetics 121 (1989), 185–199.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.Kinship
open Domains.Biology.StatisticalGenetics.PedigreePeeling
open scoped NNReal

namespace WantedExt.Biology.PedigreePeelingLinkageThresholdsWanted

/-! ## Elston–Stewart exact pedigree likelihood peeling -/

/-- **Elston–Stewart exact pedigree likelihood peeling, as a statement to prove.** As stated in
S. L. Lauritzen and N. A. Sheehan (2003), Section 3, p. 496, R. C. Elston and J. Stewart (1971)
(not read; unverified) and C. Cannings, E. A. Thompson and M. H. Skolnick (1978) (not read;
unverified) compute pedigree likelihoods by peeling; as stated in M. Fishelson and D. Geiger
(2002), Introduction, p. S189, the Elston–Stewart algorithm computes the likelihood exactly, at
a cost that grows linearly with the count of individuals when the pedigree is simple enough.
The statement to prove here puts this in this formalization's cost model, with explicit bounds.
There is a natural number $C$ with the following property. Take any number $n \ge 0$ of individuals
$0, \dots, n-1$, any pedigree on them (each individual is a founder or has a father and a mother
that both precede it in the numbering, and the father may coincide with the mother), and any
finite nonempty set $\Gamma$ of genotypes, with $G = \lvert\Gamma\rvert$ elements. The likelihood
$L(x) = \sum_{g} \prod_{i=0}^{n-1} F_i(g)$ is the sum, over all maps $g$ from the individuals to
$\Gamma$, of the product of the factors $F_i(g) = \pi_i(g_i)\,\varphi_i(g_i)$ for a founder $i$
and $F_i(g) = \tau(g_f, g_m, g_i)\,\varphi_i(g_i)$ for an individual $i$ with father $f$ and
mother $m$, where $x$ assigns the real values $\pi_i(c)$ (founder priors), $\tau(a, b, c)$
(transmission probabilities) and $\varphi_i(c)$ (penetrances) to the parameters, with no
constraint on those values. A straight-line program over the parameters is a finite list of
instructions, each reading one parameter, writing a real constant, or adding or multiplying the
results of the instructions at two positions (a position that is not earlier reads as $0$); its
output is the result of its last instruction ($0$ for the empty program). A program computes
the likelihood when its output equals $L(x)$ for every assignment $x$. The marriage graph has as
vertices the individuals and the ordered pairs $(f, m)$ of individuals; an individual $i$ and a
pair $(f, m)$ are adjacent exactly when some individual has father $f$ and mother $m$, and $i$ is
$f$, is $m$, or has father $f$ and mother $m$; no two individuals and no two pairs are adjacent.
The moral graph joins two distinct individuals when both lie in $\{c, f, m\}$ for some
individual $c$ with father $f$ and mother $m$. A peeling order is a permutation $r$ of
$\{0, \dots, n-1\}$, individual $v$ being peeled at step $r(v)$; under it, the peeling cutset of
$v$ is the set of individuals $u$ with $r(v) < r(u)$ for which some walk from $v$ to $u$ in the
moral graph has each of its vertices equal to $v$, equal to $u$, or equal to an individual $y$
with $r(y) < r(v)$. Then:

1. If the marriage graph of the pedigree has no cycle, some straight-line program with at most
   $C(n+1)G^3$ instructions computes the likelihood.
2. For every peeling order $r$ and every natural number $k$ such that the peeling cutset of
   every individual under $r$ has at most $k$ members, some straight-line program with at most
   $C(n+1)G^{k+1}$ instructions computes the likelihood.

Source: S. L. Lauritzen and N. A. Sheehan, *Graphical models for genetic analyses*, Statistical
Science 18 (2003), 489–514: Section 3, p. 496, for peeling, which they credit to R. C. Elston and
J. Stewart (1971) (not read; unverified) and to C. Cannings, E. A. Thompson and M. H. Skolnick
(1978) (not read; unverified); Section 2.3, p. 493, for pedigrees without loops as those whose
marriage node graph has no cycle, in item 1; and Section 3.1.1, p. 498, for peeling sequences
as elimination orderings whose fill-in edges make the cutsets of Cannings, Thompson and Skolnick
complete, at a cost governed by the summed sizes of the state spaces of the cliques of the
triangulated graph this produces, in item 2. M. Fishelson and D. Geiger, *Exact genetic linkage
computations for general pedigrees*, Bioinformatics 18 (2002), Suppl. 1, S189–S198,
Introduction, p. S189, for the exact Elston–Stewart computation at a cost that grows linearly
with the count of individuals, in item 1. The straight-line program cost model and the explicit
form of both bounds are this formalization's statement of the operation counts; the locators
above do not state them in this form. -/
theorem_wanted elston_stewart_peeling :
    ∃ C : ℕ, ∀ (n : ℕ) (P : Pedigree n) (γ : Type) [Fintype γ] [Nonempty γ],
      ((marriageGraph P).IsAcyclic →
        ∃ prog : List (SLPInstr (PedigreeParam n γ)),
          prog.length ≤ C * (n + 1) * Fintype.card γ ^ 3 ∧
          ∀ x, slpOutput prog x = pedigreeLikelihood P x) ∧
      ∀ (rank : Fin n ≃ Fin n) (k : ℕ), (∀ v, (peelingCutset P rank v).ncard ≤ k) →
        ∃ prog : List (SLPInstr (PedigreeParam n γ)),
          prog.length ≤ C * (n + 1) * Fintype.card γ ^ (k + 1) ∧
          ∀ x, slpOutput prog x = pedigreeLikelihood P x

/-! ## Lander–Kruglyak genome-wide linkage significance threshold -/

/-- **Lander–Kruglyak genome-wide linkage threshold, as a statement to prove.** E. S. Lander and
L. Kruglyak (1995), Box 1, equation (1), p. 242, give for a normally distributed linkage
statistic, scanned over a genome of $C$ chromosomes of total length $G$ Morgans, the mean
$(C + 2\rho G T^2)\,\alpha(T)$ of the Poisson number of regions in which it exceeds a high
level $T$, where $\alpha(T)$ is the significance level of $T$ at a single point and $\rho$
measures how fast the statistic fluctuates; they take the genome-wide level of significance of
$T$ to be about this mean when the mean is small. E. S. Lander and D. Botstein (1989),
Proposition 2, p. 192, give the corresponding approximation for a LOD score when no trait locus
is present, which their Appendix, part A3, p. 198, derives from an Ornstein–Uhlenbeck model of
the score. The statement to prove here reads that approximation, with $\alpha(T)$ the standard
normal tail, as a limit for a score with the following properties. Let $C \ge 1$ chromosomes $c$
have genetic lengths $L_c > 0$ (in Morgans), with total length
$G = \sum_c L_c$, and let $\rho$ be a real number. Suppose that, under a probability measure
$\mathbb P$, the linkage score $Z_c(t)$ at map position $t \ge 0$ of chromosome $c$ is, for each
$c$, a stationary Ornstein–Uhlenbeck process with rate $2\rho$ and noise amplitude $2\sqrt\rho$:
the rate $2\rho$ is positive, and $Z_c$ is a centered Gaussian process with
$\operatorname{Cov}(Z_c(s), Z_c(t)) = \frac{(2\sqrt\rho)^2}{4\rho}\, e^{-2\rho\lvert t-s\rvert}
= e^{-2\rho\lvert t-s\rvert}$ for all positions $s, t \ge 0$. Suppose also that every path
$t \mapsto Z_c(t)$ is continuous, and that the processes $Z_c$ of the different chromosomes are
mutually independent as random functions of $t \ge 0$ (with the product $\sigma$-algebra on
functions). Write $\bar\Phi(T)$ for the standard normal probability of the interval
$(T, \infty)$. Then, as $T \to \infty$, the ratio of the probability that $Z_c(t) \ge T$ for
some chromosome $c$ and some position $0 \le t \le L_c$ to $(C + 2\rho G T^2)\,\bar\Phi(T)$
tends to $1$.

Source: E. S. Lander and L. Kruglyak, *Genetic dissection of complex traits: guidelines for
interpreting and reporting linkage results*, Nature Genetics 11 (1995), 241–247, Box 1,
equation (1) and the footnote defining $\rho$, p. 242, for the approximation
$(C + 2\rho G T^2)\,\bar\Phi(T)$ of the genome-wide probability, with $\rho$ minus half the
derivative at $0$ of the autocorrelation of the statistic, which for the correlation
$e^{-2\rho\lvert t-s\rvert}$ above is the $\rho$ of this statement; E. S. Lander and
D. Botstein, *Mapping Mendelian factors underlying quantitative traits using RFLP linkage maps*,
Genetics 121 (1989), 185–199, Proposition 2, p. 192, and Appendix, part A3, p. 198, for the
Ornstein–Uhlenbeck model of the score. Lander and Kruglyak note that the approximation becomes
asymptotically exact for large samples and high thresholds (p. 242); its form as a limit of the
ratio as $T \to \infty$, under exactly the hypotheses above, is this formalization's reading of
it. -/
theorem_wanted lander_kruglyak_genome_wide_threshold
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {C : ℕ} (hC : 0 < C) (L : Fin C → ℝ) (hL : ∀ c, 0 < L c) (ρ : ℝ)
    (Z : Fin C → ℝ≥0 → Ω → ℝ)
    (hOU : ∀ c, IsStationaryOrnsteinUhlenbeck (2 * ρ) (2 * Real.sqrt ρ) (Z c) P)
    (hcont : ∀ c ω, Continuous fun t => Z c t ω)
    (hindep : iIndepFun (fun c ω => fun t => Z c t ω) P) :
    let normalTail : ℝ → ℝ := fun T => (gaussianReal 0 1).real (Set.Ioi T)
    let genomeWideExceedance : ℝ → ℝ := fun T =>
      ((C : ℝ) + 2 * ρ * (∑ c, L c) * T ^ 2) * normalTail T
    Tendsto (fun T : ℝ =>
        P.real {ω | ∃ c, ∃ t : ℝ≥0, (t : ℝ) ≤ L c ∧ T ≤ Z c t ω} / genomeWideExceedance T)
      atTop (𝓝 1)

end WantedExt.Biology.PedigreePeelingLinkageThresholdsWanted
