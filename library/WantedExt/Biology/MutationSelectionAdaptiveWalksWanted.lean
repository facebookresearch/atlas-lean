/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Mutation, selection and adaptive walks

Six statements to prove about the balance of mutation and selection and about adaptive walks.
The exact hypotheses and conclusions are in the docstrings of the statements.

1. **Kingman's house-of-cards theorem.** In the house-of-cards recursion with mutation
   probability $u$ and a mutant fitness distribution $q$ on $[0, 1]$, the fitness distributions
   started from a distribution on $[0, 1]$ whose largest fitness value is $1$ converge. When $u$
   is below the critical value $u_c = \bigl(\int q(dx) / (1 - x)\bigr)^{-1}$, the limit has an
   atom of mass $1 - u / u_c$ at the maximal fitness $1$.
2. **Orr's snowball theorem.** Two lineages that have diverged by $K$ substitutions have exactly
   $\binom{K}{2}$ untested two-locus allelic combinations, and if each of them is an
   incompatibility with probability $p$, the expected number of pairwise incompatibilities is
   $p K (K - 1) / 2$.
3. **Gillespie–Orr extreme-value theory.** For fitnesses in the Gumbel domain of attraction, the
   normalized spacings between the top fitnesses converge to independent exponentials with means
   proportional to $1, 1/2, 1/3, \dots$, and for such spacings Orr's mean probability of a step
   from fitness rank $i$ to rank $j$ is $\frac{1}{i - 1} \sum_{k=j}^{i-1} \frac{1}{k}$.
4. **Gillespie's within-generation variance.** The expected allele frequency among the offspring
   has a correction of order $1 / N$ that involves the offspring-number variances.
5. **Index of dispersion of an episodic substitution process.** For substitutions in bursts at
   the epochs of a renewal process, the variance-to-mean ratio of the number of substitutions
   converges to $v_B / m_B + m_B v_\tau / m_\tau^2$.
6. **Kimura–Maruyama asexual mutation load.** In an infinite asexual population at equilibrium
   between selection and Poisson mutation with mean $U$, the mean fitness is $e^{-U}$ times the
   fitness of the mutation-free class.

## References

Works read first-hand, each in the version named: the arXiv version where one is given,
otherwise the published article.

- L. Yuan, *Kingman's House-of-Cards model: random mutation probabilities and random matrices*,
  arXiv:1903.10993v2 (2019), Section 1.1, display (1) and Theorem 1. Credited for the
  house-of-cards statement.
- L. Yuan, *Kingman's model with random mutation probabilities: convergence and condensation
  II*, arXiv:2001.07878v1 (2020), Section 2.1, Theorem 1. Credited for the house-of-cards
  statement.
- S. Dereich and P. Mörters, *Emergence of condensation in Kingman's model of selection and
  mutation*, arXiv:1207.6203v1 (2012), Section 1, pp. 1–2. Credited for the house-of-cards
  statement.
- A. Kalirad and R. B. R. Azevedo, *Spiraling complexity: a test of the snowball effect in a
  computational model of RNA folding*, Genetics 206 (2017), 377–388, Introduction, Eqs. (1) and
  (2). Credited for the snowball statement.
- D. R. Rokyta, P. Joyce, S. B. Caudle and H. A. Wichman, *An empirical test of the mutational
  landscape model of adaptation using a single-stranded DNA virus*, Nat. Genet. 37 (2005),
  441–444, p. 441. Credited for the extreme-value statement.
- P. Joyce, D. R. Rokyta, C. J. Beisel and H. A. Orr, *A general extreme value theory model for
  the adaptation of DNA sequences under strong selection and weak mutation*, Genetics 180
  (2008), 1627–1643, section The Model and Eqs. (7) and (8). Credited for the extreme-value
  statement.
- J. H. Gillespie, *Natural selection for within-generation variance in offspring number II.
  Discrete haploid models*, Genetics 81 (1975), 403–413, pp. 404–407 and Appendix II,
  pp. 412–413. Credited for the variance statement.
- B. Patch, Y. Nazarathy and T. Taimre, *A correction term for the covariance of renewal-reward
  processes with multivariate rewards*, Statist. Probab. Lett. 102 (2015), 1–7, Section 1 and
  Theorems 1 and 2. Credited for the episodic clock statement.
- T. Bedford and D. L. Hartl, *Overdispersion of the molecular clock: temporal variation of
  gene-specific substitution rates in Drosophila*, Mol. Biol. Evol. 25 (2008), 1631–1638,
  Discussion. Credited for the episodic model.
- T. Ohta and J. H. Gillespie, *Development of neutral and nearly neutral theories*, Theor.
  Popul. Biol. 49 (1996), 128–142, p. 134. Credited for the episodic model.
- M. Kimura and T. Maruyama, *The mutational load with epistatic gene interactions in fitness*,
  Genetics 54 (1966), 1337–1351, Section 3, p. 1343. Credited for the asexual mean fitness
  statement.

Works named as the works above cite them:

- J. F. C. Kingman, *A simple model for the balance between selection and mutation*, J. Appl.
  Probab. 15 (1978), 1–12 (not read; unverified), as cited in Yuan (2019), Section 1.1; only its
  abstract was read.
- H. A. Orr, *The population genetics of speciation: the evolution of hybrid incompatibilities*,
  Genetics 139 (1995), 1805–1813 (not read; unverified), as cited in Kalirad and Azevedo,
  Introduction.
- J. H. Gillespie, *A simple stochastic gene substitution model*, Theor. Popul. Biol. 23 (1983),
  202–215 (not read; unverified), and *Molecular evolution over the mutational landscape*,
  Evolution 38 (1984), 1116–1129 (not read; unverified), as cited in Joyce et al., section The
  Model.
- H. A. Orr, *The population genetics of adaptation: the adaptation of DNA sequences*, Evolution
  56 (2002), 1317–1330 (not read; unverified), as cited in Joyce et al., Eq. (8), and in
  Rokyta et al., p. 441.
- J. H. Gillespie, *Natural selection for within-generation variance in offspring number*,
  Genetics 76 (1974), 601–606 (not read; unverified), as cited in Gillespie (1975), pp. 403
  and 411.
- J. H. Gillespie, *The molecular clock may be an episodic clock*, Proc. Natl. Acad. Sci. USA 81
  (1984), 8009–8013 (not read; unverified), as cited in Bedford and Hartl, Discussion, and in
  Ohta and Gillespie, p. 134.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace WantedExt.Biology.MutationSelectionAdaptiveWalksWanted

/-! ## Kingman's house-of-cards model -/

/-- **Kingman's house-of-cards convergence theorem, as a statement to prove.**

Let $0 < u < 1$ be the mutation probability, and let $q$, the fitness distribution of new
mutants, be a probability measure on $\mathbb{R}$ with $q(\mathbb{R} \setminus [0, 1]) = 0$ and
$q \ne \delta_0$. For a probability measure $p$ on $\mathbb{R}$ with
$p(\mathbb{R} \setminus [0, 1]) = 0$ and mean fitness $\bar w_p = \int y \, p(dy)$, one
generation of the house-of-cards recursion gives the measure
$$T(p)(dx) = \frac{1 - u}{\bar w_p} \, x \, p(dx) + u \, q(dx).$$
Let $p_0$ be a probability measure on $\mathbb{R}$ with $p_0(\mathbb{R} \setminus [0, 1]) = 0$
and $p_0((1 - \varepsilon, \infty)) > 0$ for every $\varepsilon > 0$, so that the largest fitness
value of $p_0$ is $1$, and put $p_n = T^n(p_0)$. Say that $p_n$ converges weakly to a finite
measure $\kappa$ when $\int f \, dp_n \to \int f \, d\kappa$ for every bounded continuous function
$f \colon \mathbb{R} \to \mathbb{R}$. Put
$$I = \int \frac{q(dx)}{1 - x} \in [0, \infty],$$
where the integrand is $+\infty$ for $x \ge 1$, and take the product $u I$ in $[0, \infty]$.
Then the following two statements hold.

1. (Mutation prevails.) If $u I \ge 1$, there is a real number $s \ge 1 - u$ with
   $$\int \frac{u s}{s - (1 - u) x} \, q(dx) = 1$$
   such that $p_n$ converges weakly to the measure with density
   $x \mapsto u s / (s - (1 - u) x)$ with respect to $q$.
2. (Condensation.) If $u I < 1$, then $p_n$ converges weakly to
   $$\frac{u}{1 - x} \, q(dx) + (1 - u I) \, \delta_1(dx),$$
   where $\delta_1$ is the unit point mass at $1$.

Throughout, a density is replaced by $0$ where it is negative, and a quotient whose denominator
vanishes is read as $0$.

Source: L. Yuan, *Kingman's House-of-Cards model: random mutation probabilities and random
matrices*, arXiv:1903.10993v2 (2019), Section 1.1, Theorem 1, states both cases for the
recursion (1) there, started from any distribution whose largest fitness value is a given $h$;
with $h = 1$ the two case conditions there are $u I \ge 1$ and $u I < 1$. In the first case the
convergence there is in total variation and $s$ is the unique solution of (3) there; in the
second case it is weak convergence to the measure of statement 2. Yuan writes there that Kingman
proved the convergence for $h = 1$, the case stated here. L. Yuan, *Kingman's model with random
mutation probabilities: convergence and condensation II*, arXiv:2001.07878v1 (2020),
Section 2.1, Theorem 1, states the same two cases and sets aside the mutant distribution
$\delta_0$. S. Dereich and P. Mörters, *Emergence of condensation in Kingman's model of
selection and mutation*, arXiv:1207.6203v1 (2012), Section 1, pp. 1–2, report the same
recursion, the same dichotomy, and the limit with the atom whose mass is their (1.1). The
theorem is credited to J. F. C. Kingman, *A simple model for the balance between selection and
mutation*, J. Appl. Probab. 15 (1978), 1–12 (not read; unverified), as cited in Yuan (2019),
Section 1.1; the abstract of that paper, which was read, describes the same threshold between a
limit that reweights the mutant distribution and a limit with an atom at the top fitness. This
formalization asks only for weak convergence in statement 1 and leaves out the uniqueness of
$s$. -/
theorem_wanted kingman_house_of_cards_equilibrium
    (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : q (Set.Icc 0 1)ᶜ = 0) (hq₀ : q ≠ Measure.dirac (0 : ℝ))
    (p₀ : Measure ℝ) [IsProbabilityMeasure p₀] (hp₀ : p₀ (Set.Icc 0 1)ᶜ = 0)
    (hsup : ∀ ε : ℝ, 0 < ε → 0 < p₀ (Set.Ioi (1 - ε))) :
    let I : ℝ≥0∞ := ∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂q
    let hocStep : Measure ℝ → Measure ℝ := fun p =>
      ENNReal.ofReal ((1 - u) / ∫ y, y ∂p) • p.withDensity (fun x => ENNReal.ofReal x) +
        ENNReal.ofReal u • q
    let pSeq : ℕ → Measure ℝ := fun n => hocStep^[n] p₀
    let ConvergesWeakly : Measure ℝ → Prop := fun κ =>
      ∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n => ∫ x, f x ∂(pSeq n)) atTop (𝓝 (∫ x, f x ∂κ))
    (1 ≤ ENNReal.ofReal u * I → ∃ s : ℝ, 1 - u ≤ s ∧
      ∫ x, u * s / (s - (1 - u) * x) ∂q = 1 ∧
      ConvergesWeakly (q.withDensity (fun x => ENNReal.ofReal (u * s / (s - (1 - u) * x))))) ∧
    (ENNReal.ofReal u * I < 1 →
      ConvergesWeakly (q.withDensity (fun x => ENNReal.ofReal (u / (1 - x))) +
        (1 - ENNReal.ofReal u * I) • Measure.dirac (1 : ℝ)))

/-! ## Orr's snowball theorem -/

/-- **Orr's snowball theorem for Dobzhansky–Muller incompatibilities, as a statement to
prove.**

Two lineages, labeled $1$ and $2$, descend from a common ancestor. Let $K \ge 0$, and let $K$
substitutions occur at the distinct loci $0, 1, \dots, K - 1$, in this order, substitution $i$
in lineage $\ell(i) \in \{1, 2\}$. For $0 \le t \le K$, after the first $t$ substitutions the
genome of lineage $c$ carries the derived allele at the loci $i < t$ with $\ell(i) = c$, and the
ancestral allele at every other locus. A two-locus allelic combination is a pair $(S, D)$ of a
set $S$ of two loci and a subset $D \subseteq S$, the loci of $S$ that carry the derived allele.
The combination is untested if there are no lineage $c$ and time $0 \le t \le K$ such that $D$
is exactly the set of loci of $S$ at which the genome of lineage $c$ after $t$ substitutions
carries the derived allele. Let $\mathcal{U}_2$ be the set of untested two-locus combinations.

Let $(\Omega, P)$ be a probability space and $p$ a real number, and for every pair $c$ of sets
of loci let $A_c \subseteq \Omega$ be a set, the event that $c$ is an incompatibility. Assume
that the sets $A_c$ with $c \in \mathcal{U}_2$ are measurable and that each has probability
$p$, and let $X(\omega)$ be the number of $c \in \mathcal{U}_2$ with $\omega \in A_c$. Then the
following two statements hold.

1. (Untested pairs.) $|\mathcal{U}_2| = \binom{K}{2}$.
2. (Snowball.) $\mathbb{E}[X] = p K (K - 1) / 2$.

Source: A. Kalirad and R. B. R. Azevedo, *Spiraling complexity: a test of the snowball effect in
a computational model of RNA folding*, Genetics 206 (2017), 377–388, Introduction, Eqs. (1) and
(2), present Orr's model of the accumulation of simple incompatibilities: when two populations
that differ at $k$ loci undergo one more substitution, the new derived allele can form an
incompatibility with the allele that the other population carries at each of the $k$ loci
substituted before, with probability $p$, so the expected number grows by $p k$ (their Eq. (1));
starting from none after the first substitution, it equals $p k (k - 1) / 2$ (their Eq. (2)).
Statement 2 is their Eq. (2) with $k = K$. Statement 1 counts the candidate pairs of that model:
the untested combination on two loci is the later derived allele together with the allele of
the other lineage at the earlier locus, and the substitution that makes $k + 1$ loci differ adds
$k$ of them. The model is credited to H. A. Orr, *The population genetics of speciation: the
evolution of hybrid incompatibilities*, Genetics 139 (1995), 1805–1813 (not read; unverified),
as cited in Kalirad and Azevedo, Introduction. This formalization adds the encoding of
combinations as pairs $(S, D)$ tested through the genomes of both lineages at all times. -/
theorem_wanted orr_snowball_theorem
    (K : ℕ) (ℓ : Fin K → Bool) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (A : Finset (Fin K) × Finset (Fin K) → Set Ω) :
    let untestedPairs : Finset (Finset (Fin K) × Finset (Fin K)) :=
      Finset.univ.filter fun SD =>
        SD.1.card = 2 ∧ SD.2 ⊆ SD.1 ∧
          ∀ c : Bool, ∀ t : Fin (K + 1),
            SD.2 ≠ SD.1.filter fun (i : Fin K) => i.1 < t.1 ∧ ℓ i = c
    let numIncompat : Ω → ℕ := fun ω =>
      ∑ c ∈ untestedPairs, (A c).indicator (fun _ => (1 : ℕ)) ω
    (∀ c ∈ untestedPairs, MeasurableSet (A c)) →
    (∀ c ∈ untestedPairs, (P (A c)).toReal = p) →
    untestedPairs.card = K.choose 2 ∧
    ∫ ω, (numIncompat ω : ℝ) ∂P = p * ((K : ℝ) * ((K : ℝ) - 1) / 2)

/-! ## Gillespie–Orr extreme-value theory of the mutational landscape -/

/-- **Gillespie–Orr extreme-value theorem for adaptive walks, as a statement to prove.**

Let $(\Omega, P)$ be a probability space and let $W_0, W_1, W_2, \dots$ be independent,
identically distributed real random variables on it, the fitnesses of the competing alleles.
Assume that the law of $W_0$ is in the Gumbel domain of attraction: there are real numbers
$a_n > 0$ and $b_n$ such that, for every real $x$,
$$P(W_0 \le a_n x + b_n)^n \to \exp(-e^{-x}) \quad (n \to \infty).$$
For $n \ge 0$ and $k \ge 1$ let $W^{(n)}_k$ be the $k$-th largest of the values
$W_0, \dots, W_{n-1}$, counted with multiplicity, and $0$ when $k > n$. Let $E_0, E_1, \dots$
be independent random variables on a probability space $(\Omega', Q)$, each exponential with
mean $1$. Then the following two statements hold.

1. (Exponential spacings.) There is a constant $C > 0$ such that, for every $r \ge 0$, the
   random vector
   $$\left( \frac{W^{(n)}_{k+1} - W^{(n)}_{k+2}}{a_n} \right)_{0 \le k < r}$$
   converges in distribution, as $n \to \infty$, to the random vector
   $(C E_k / (k + 1))_{0 \le k < r}$.
2. (Mean transition probability.) Let $1 \le j < i$ be integers, and for $1 \le l < i$ put
   $S_l = \sum_{k=l}^{i-1} E_{k-1} / k$. When the spacing between the fitnesses of ranks $k$
   and $k + 1$ is $E_{k-1} / k$, the limit in statement 1 with $C = 1$, the number $S_l$ is the
   fitness of rank $l$ minus the fitness of rank $i$. Then
   $$\mathbb{E}\left[ \frac{S_j}{S_1 + \dots + S_{i-1}} \right]
     = \frac{1}{i - 1} \sum_{k=j}^{i-1} \frac{1}{k}.$$

A quotient whose denominator vanishes is read as $0$.

Source: D. R. Rokyta, P. Joyce, S. B. Caudle and H. A. Wichman, *An empirical test of the
mutational landscape model of adaptation using a single-stranded DNA virus*, Nat. Genet. 37
(2005), 441–444, p. 441, state that for a fitness law whose tail is exponential, the gaps
between the fitnesses of alleles of consecutive ranks are, by extreme value theory,
asymptotically independent exponentials with means $C, C/2, C/3, \dots$ for a constant $C$,
which is statement 1. On the same page they give Orr's mean transition probability: with
fixation probabilities proportional to selection coefficients, the chance that a walk at rank
$i$ next fixes the allele of rank $j$ is $S_j / (S_1 + \dots + S_{i-1})$, and its average over
the random selection coefficients is the right side of statement 2. P. Joyce, D. R. Rokyta,
C. J. Beisel and H. A. Orr, *A general extreme value theory model for the adaptation of DNA
sequences under strong selection and weak mutation*, Genetics 180 (2008), 1627–1643, section
The Model, state that in the Gumbel domain the spacings between the upper order statistics are
independent exponentials, the property that Gillespie and Orr use; in the Results, at Eqs. (7)
and (8), they credit the transition rule to Gillespie and its mean under the Gumbel domain to
Orr. Statement 1 is credited to J. H. Gillespie, *A simple stochastic gene substitution model*,
Theor. Popul. Biol. 23 (1983), 202–215 (not read; unverified), and *Molecular evolution over the
mutational landscape*, Evolution 38 (1984), 1116–1129 (not read; unverified), as cited in Joyce
et al., section The Model, and statement 2 to H. A. Orr, *The population genetics of
adaptation: the adaptation of DNA sequences*, Evolution 56 (2002), 1317–1330
(not read; unverified), as cited in Joyce et al., Eq. (8). The quotient in statement 2 does not
depend on the scale $C$, so the statement takes $C = 1$. -/
theorem_wanted gillespie_orr_extreme_value_landscape
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (W : ℕ → Ω → ℝ) (hindep : iIndepFun W P) (hident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hgumbel : ∀ x : ℝ, Tendsto (fun n : ℕ => (P {ω | W 0 ω ≤ a n * x + b n}).toReal ^ n)
      atTop (𝓝 (Real.exp (-Real.exp (-x)))))
    (E : ℕ → Ω' → ℝ) (hEindep : iIndepFun E Q) (hElaw : ∀ k, HasLaw (E k) (expMeasure 1) Q) :
    let rankedW : ℕ → ℕ → Ω → ℝ := fun n k ω =>
      (((List.range n).map (fun i => W i ω)).mergeSort (fun x y => decide (y ≤ x))).getD
        (k - 1) 0
    let excess : ℕ → ℕ → Ω' → ℝ := fun i l ω =>
      ∑ k ∈ Finset.Ico l i, E (k - 1) ω / (k : ℝ)
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, TendstoInDistribution
      (fun n ω => fun k : Fin r =>
        (rankedW n ((k : ℕ) + 1) ω - rankedW n ((k : ℕ) + 2) ω) / a n)
      atTop (fun ω => fun k : Fin r => C * E (k : ℕ) ω / ((k : ℝ) + 1)) (fun _ => P) Q) ∧
    ∀ i j : ℕ, 1 ≤ j → j < i →
      ∫ ω, excess i j ω / ∑ l ∈ Finset.Ico 1 i, excess i l ω ∂Q =
        1 / ((i : ℝ) - 1) * ∑ k ∈ Finset.Ico j i, 1 / (k : ℝ)

/-! ## Gillespie's within-generation variance penalty -/

/-- **Gillespie's within-generation variance theorem, as a statement to prove.**

A haploid population of size $N$ has $n_N$ carriers of allele $0$ and $N - n_N$ carriers of
allele $1$, where $n_N \le N$ for every $N \ge 0$ and $n_N / N \to x$ as $N \to \infty$; put
$x_N = n_N / N$. On a probability space $(\Omega, P)$, let $\xi_{i,k}$, for $i \in \{0, 1\}$
and $k \ge 0$, be mutually independent, square integrable random variables with values in the
positive integers, such that $\xi_{i,k}$ has the law of $\xi_{i,0}$ for every $k$; $\xi_{i,k}$
is the offspring number of the $k$-th carrier of allele $i$. Let $\mu_i$ and $\sigma_i^2$ be the
mean and the variance of $\xi_{i,0}$, and put $\bar w(y) = y \mu_0 + (1 - y) \mu_1$. Let
$$F_N = \frac{\sum_{k < n_N} \xi_{0,k}}
  {\sum_{k < n_N} \xi_{0,k} + \sum_{k < N - n_N} \xi_{1,k}}$$
be the frequency of allele $0$ among the offspring. Then the following two statements hold as
$N \to \infty$.

1. (Expansion to order $1 / N$.)
   $$\mathbb{E}[F_N] - x_N = \frac{x_N (1 - x_N) (\mu_0 - \mu_1)}{\bar w(x_N)}
     - \frac{x (1 - x) (\mu_1 \sigma_0^2 - \mu_0 \sigma_1^2)}{N \, \bar w(x)^3} + o(1 / N).$$
2. (Equal means.) If $\mu_0 = \mu_1$, then
   $$N (\mathbb{E}[F_N] - x_N) \to -\frac{x (1 - x) (\sigma_0^2 - \sigma_1^2)}{\mu_0^2}.$$

A quotient whose denominator vanishes is read as $0$; this happens only for $N = 0$, where
$x_0 = 0$ and $F_0 = 0$.

Source: J. H. Gillespie, *Natural selection for within-generation variance in offspring number
II. Discrete haploid models*, Genetics 81 (1975), 403–413. On pp. 404–405 the offspring numbers
of the carriers of the two alleles are mutually independent nonnegative integer random
variables, identically distributed within each allele, and by (7a) and (7b), p. 405, and the
remark after them on p. 406, the expected allele frequency after culling equals the expected
frequency $F_N$ among the offspring. Appendix II, pp. 412–413, expands this expectation by a
geometric series: the leading term is $x_N \mu_0 / \bar w(x_N)$, which gives the first term of
statement 1, and the term of order $1 / n$ is the second term of statement 1, with the frequency
$p = i / n$ in place of $x$. With means that differ by order $1 / n$, the same appendix and
(11a), p. 406, give the drift coefficient, whose case of equal means is statement 2. Offspring
numbers that are never $0$ are Gillespie's assumption for culling without replacement, p. 407,
where he states that the drift coefficient is unchanged. Gillespie keeps $p$ fixed as $n$ grows
and writes the remainder as of order $1 / n^2$ without listing moment conditions; this
formalization lets $x_N$ converge to $x$, evaluates the correction at $x$, and asks for a
remainder $o(1 / N)$ under finite variances. Gillespie (1975), pp. 403 and 411, says that the
main properties of this selection were given in J. H. Gillespie, *Natural selection for
within-generation variance in offspring number*, Genetics 76 (1974), 601–606
(not read; unverified). -/
theorem_wanted gillespie_within_generation_variance_penalty
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Fin 2 → ℕ → Ω → ℝ) (hindep : iIndepFun (fun ik : Fin 2 × ℕ => ξ ik.1 ik.2) P)
    (hident : ∀ i k, IdentDistrib (ξ i k) (ξ i 0) P P)
    (hpos : ∀ i k ω, ∃ m : ℕ, 0 < m ∧ ξ i k ω = (m : ℝ)) (hL2 : ∀ i, MemLp (ξ i 0) 2 P)
    (x : ℝ) (n : ℕ → ℕ) (hn : ∀ N, n N ≤ N)
    (hnx : Tendsto (fun N : ℕ => (n N : ℝ) / N) atTop (𝓝 x)) :
    let μ : Fin 2 → ℝ := fun i => ∫ ω, ξ i 0 ω ∂P
    let σ2 : Fin 2 → ℝ := fun i => variance (ξ i 0) P
    let xN : ℕ → ℝ := fun N => (n N : ℝ) / N
    let wbar : ℝ → ℝ := fun y => y * μ 0 + (1 - y) * μ 1
    let X' : ℕ → Ω → ℝ := fun N ω =>
      (∑ k ∈ Finset.range (n N), ξ 0 k ω) /
        (∑ k ∈ Finset.range (n N), ξ 0 k ω + ∑ k ∈ Finset.range (N - n N), ξ 1 k ω)
    Tendsto (fun N : ℕ => (N : ℝ) * ((∫ ω, X' N ω ∂P) - xN N -
        xN N * (1 - xN N) * (μ 0 - μ 1) / wbar (xN N))) atTop
      (𝓝 (-(x * (1 - x) * (μ 1 * σ2 0 - μ 0 * σ2 1) / wbar x ^ 3))) ∧
    (μ 0 = μ 1 → Tendsto (fun N : ℕ => (N : ℝ) * ((∫ ω, X' N ω ∂P) - xN N)) atTop
      (𝓝 (-(x * (1 - x) * (σ2 0 - σ2 1) / μ 0 ^ 2))))

/-! ## Gillespie's overdispersed molecular clock -/

/-- **Index of dispersion of Gillespie's episodic substitution process, as a statement to
prove.**

On a probability space $(\Omega, P)$, let $(\tau_k, B_k)$, for $k \ge 0$, be independent,
identically distributed pairs of random variables, with $\tau_k$ real and $B_k$ a natural
number: selective episode $k$ occurs at time $\tau_0 + \dots + \tau_k$ and produces a burst of
$B_k$ substitutions. Assume that $\tau_k > 0$ and $B_k \ge 1$ at every sample point for every
$k$, that $\tau_0$ and $B_0$ are independent, that the law of $\tau_0$ is absolutely continuous
with respect to Lebesgue measure, and that $\tau_0$ has a finite third moment and $B_0$ a finite
second moment; let $m_\tau$ and $v_\tau$ be the mean and the variance of $\tau_0$, and $m_B$ and
$v_B$ the mean and the variance of $B_0$. For real $t$ let $M_t$ be the largest integer $k \ge 0$
with $\tau_0 + \dots + \tau_{k-1} \le t$, and $M_t = 0$ when there is no largest such $k$; let
$N_t = B_0 + \dots + B_{M_t - 1}$ be the number of substitutions by time $t$. Then, as
$t \to \infty$,
$$\frac{\operatorname{Var}(N_t)}{\mathbb{E}[N_t]} \to \frac{v_B}{m_B}
  + m_B \frac{v_\tau}{m_\tau^2}.$$

Source: B. Patch, Y. Nazarathy and T. Taimre, *A correction term for the covariance of
renewal-reward processes with multivariate rewards*, Statist. Probab. Lett. 102 (2015), 1–7,
Section 1, (1), pp. 1–2, define the renewal-reward process of independent, identically
distributed pairs of a period length and a reward, whose value at time $t$ adds up the rewards
of the periods completed by $t$; with periods $\tau_k$ and rewards $B_k$ this is $N_t$. Their
standing assumption on p. 1 that periods and rewards are almost surely nonzero holds here, and
an absolutely continuous law is spread out in the sense defined on their p. 2. Their Theorem 1,
p. 2, which they present as a restatement of Lemma 1 of M. Brown and H. Solomon (1975)
(not read; unverified), gives $\mathbb{E}[N_t] = (m_B / m_\tau) t + b + o(1)$ for a
non-lattice period law with the moments assumed here. Their Theorem 2, p. 3, with the two
rewards equal, which by their remark (ii) on p. 3 is Brown and Solomon's variance result, gives
$\operatorname{Var}(N_t) = c t + d + o(1)$ with
$c = \operatorname{Var}(B_0 - (m_B / m_\tau) \tau_0) / m_\tau$ for a spread-out period law with
these moments. The statement is the quotient of the two expansions, with $c$ written out by the
independence of $\tau_0$ and $B_0$. The model is the episodic clock as T. Bedford and
D. L. Hartl, *Overdispersion of the molecular clock: temporal variation of gene-specific
substitution rates in Drosophila*, Mol. Biol. Evol. 25 (2008), 1631–1638, Discussion, second
paragraph of the part on temporal variation in substitution rate, describe it: bursts of
substitutions driven by adaptive evolution, a Poisson number of events each producing a random
number of substitutions. T. Ohta and J. H. Gillespie, *Development of neutral and nearly neutral
theories*, Theor. Popul. Biol. 49 (1996), 128–142, p. 134, likewise describe episodic evolution
as bursts of substitutions between quiet periods. Both credit the model to J. H. Gillespie, *The
molecular clock may be an episodic clock*, Proc. Natl. Acad. Sci. USA 81 (1984), 8009–8013
(not read; unverified). The read renewal-reward theorems allow renewal waiting times between
episodes, so this formalization states the limit for them rather than only for Poisson
episodes. -/
theorem_wanted gillespie_overdispersed_molecular_clock
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
    (hindep : iIndepFun (fun k ω => (τ k ω, B k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω => (τ k ω, B k ω)) (fun ω => (τ 0 ω, B 0 ω)) P P)
    (hτB : IndepFun (τ 0) (B 0) P) (hτpos : ∀ k ω, 0 < τ k ω) (hBpos : ∀ k ω, 1 ≤ B k ω)
    (hτac : P.map (τ 0) ≪ volume)
    (hτL3 : MemLp (τ 0) 3 P) (hBL2 : MemLp (fun ω => (B 0 ω : ℝ)) 2 P) :
    let nEpisodes : ℝ → Ω → ℕ := fun t ω => sSup {k : ℕ | ∑ j ∈ Finset.range k, τ j ω ≤ t}
    let nSubs : ℝ → Ω → ℕ := fun t ω => ∑ k ∈ Finset.range (nEpisodes t ω), B k ω
    let N : ℝ → Ω → ℝ := fun t ω => (nSubs t ω : ℝ)
    let mτ := ∫ ω, τ 0 ω ∂P
    let vτ := variance (τ 0) P
    let mB := ∫ ω, (B 0 ω : ℝ) ∂P
    let vB := variance (fun ω => (B 0 ω : ℝ)) P
    Tendsto (fun t => variance (N t) P / ∫ ω, N t ω ∂P) atTop
      (𝓝 (vB / mB + mB * (vτ / mτ ^ 2)))

/-! ## Kimura–Maruyama asexual mutation load -/

/-- **Kimura–Maruyama asexual equilibrium mean fitness, as a statement to prove.**

Let $U \ge 0$ be the mean number of new deleterious mutations per genome and generation, and let
$(w_k)_{k \ge 0}$ and $(p_k)_{k \ge 0}$ be sequences of nonnegative real numbers: $w_k$ is the
fitness of a genome carrying $k$ deleterious mutations, and $p_k$ is the frequency of such
genomes in an infinite asexual population, so that $\sum_{k \ge 0} p_k = 1$. Assume that the
series $\bar w = \sum_{k \ge 0} w_k p_k$ converges and that $\bar w > 0$. One generation of
selection followed by Poisson mutation with mean $U$ turns $p$ into
$$p'_k = \sum_{j=0}^{k} \frac{w_j p_j}{\bar w} \, e^{-U} \frac{U^{k-j}}{(k-j)!}.$$
If $p'_k = p_k$ for every $k$ and $p_0 > 0$, then $\bar w = w_0 e^{-U}$.

Source: M. Kimura and T. Maruyama, *The mutational load with epistatic gene interactions in
fitness*, Genetics 54 (1966), 1337–1351, Section 3, p. 1343. For an asexual population in which
individuals with $i$ mutant genes have fitness $w_i$ and new mutations are Poisson with mean
$2M$ per individual, their (3.1) is the recursion above, for fitnesses of any form; their (3.2)
gives the frequency of the mutation-free class in the next generation, and at equilibrium their
(3.3) gives $\bar w = w_0 e^{-2M}$, which is the statement with $U = 2M$. They conclude on the
same page that epistasis does not lower the mutation load of an asexual population. -/
theorem_wanted asexual_equilibrium_mean_fitness
    (U : ℝ) (hU : 0 ≤ U) (w p : ℕ → ℝ) (hw₀ : ∀ k, 0 ≤ w k) (hp₀ : ∀ k, 0 ≤ p k)
    (hp₁ : HasSum p 1) (hw : 0 < ∑' i, w i * p i) (h0 : 0 < p 0) :
    let pois : ℕ → ℝ := fun j => Real.exp (-U) * U ^ j / (j.factorial : ℝ)
    let loadStep : ℕ → ℝ := fun k =>
      ∑ j ∈ Finset.range (k + 1), w j * p j / (∑' i, w i * p i) * pois (k - j)
    (∀ k, loadStep k = p k) →
    ∑' i, w i * p i = w 0 * Real.exp (-U)

end WantedExt.Biology.MutationSelectionAdaptiveWalksWanted
