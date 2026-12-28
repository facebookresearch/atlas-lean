/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Social, sexual and cultural evolution

Nine statements to prove, covering seven results of social, sexual and cultural evolution:

1. **Charlesworth's weak-selection theorem.** In a diploid age-structured population under
   selection of strength $\varepsilon$, the reproductive-value-weighted allele frequencies
   $\tilde p_k$ eventually change per unit time by $\tilde p_k (r_k - \bar r)$ up to an error of
   at most $C \varepsilon^2$, where the $r_{ij}$ are the Euler–Lotka intrinsic rates of the
   genotypes, $r_k = \sum_j \tilde p_j r_{kj}$ and
   $\bar r = \sum_{i,j} \tilde p_i \tilde p_j r_{ij}$.
2. **Hamilton's local mate competition.** With $n \ge 2$ diploid foundresses per patch, the
   proportion of sons $(n-1)/(2n)$ is strictly uninvadable and is the only uninvadable proportion
   in $(0, 1)$; under haplodiploidy the first-order invasion fitness of a mutant raising the
   proportion of sons is positive below and zero exactly at $(n-1)(2n-1)/(n(4n-1))$.
3. **Kirkpatrick's line of equilibria.** When $a(1-s) > 1$, the equilibria of the haploid
   two-locus sexual-selection model at which the trait locus is polymorphic are exactly the
   points of an open segment of a straight line in the plane of preference and trait frequencies.
4. **Grafen's handicap principle.** Under a single-crossing condition and an upper bound on the
   ratio of the marginal benefit of the response to the marginal cost of the signal, an honest
   signalling equilibrium exists, and in every differentiable honest signalling equilibrium the
   signal satisfies the local incentive-compatibility equation, increases strictly with quality
   and is strictly costly above the lowest quality.
5. **Taylor's cancellation theorem.** In the infinite-island model with local density
   regulation, the inclusive-fitness effect of altruism with cost $c$ equals
   $-c(1-F)/\bar f$, where $F$ is the relatedness of patch-mates and $\bar f$ the mean fecundity.
6. **Cavalli-Sforza and Feldman's threshold theorem.** For vertical and oblique transmission of
   a dichotomous cultural trait under viability selection, the invasion multipliers of the two
   pure states decide between fixation, elimination and bistability, and the two pure states
   are never both invadable.
7. **Shoval–Alon archetype theorem.** When the performance at each task decreases with a common
   Mahalanobis distance to the archetype of that task, the Pareto-optimal phenotypes form the
   convex hull of the archetypes.

## References

- R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press, Oxford, 1930
  (first edition).
- B. Charlesworth, *Selection in populations with overlapping generations. I. The use of
  Malthusian parameters in population genetics*, Theor. Popul. Biol. 1 (1970), 352–370
  (not read; unverified).
- B. Charlesworth, *Evolution in Age-Structured Populations*, Cambridge University Press, 1980
  (not read; unverified).
- B. Charlesworth, *Evolution in Age-Structured Populations*, 2nd ed., Cambridge University
  Press, 1994; only the opening sections of Chapters 3 and 4 were read.
- S. Engen, R. Lande and B.-E. Sæther, *Reproductive value and fluctuating selection in an
  age-structured population*, Genetics 183 (2009), 629–637.
- W. D. Hamilton, *Extraordinary sex ratios*, Science 156 (1967), 477–488.
- W. D. Hamilton, in M. S. Blum and N. A. Blum (eds.), *Reproductive Competition and Sexual
  Selection in Insects*, Academic Press, New York, 1979, 167–220 (not read; unverified).
- P. D. Taylor and M. G. Bulmer, *Local mate competition and the sex ratio*, J. Theor. Biol. 86
  (1980), 409–419 (not read; unverified).
- D. M. Shuker and S. A. West, *Information constraints and the precision of adaptation: sex ratio
  manipulation in wasps*, Proc. Natl. Acad. Sci. USA 101 (2004), 10363–10367.
- D. M. Shuker, I. Pen, A. B. Duncan, S. E. Reece and S. A. West, *Sex ratios under asymmetrical
  local mate competition: theory and a test with parasitoid wasps*, Am. Nat. 166 (2005),
  301–316.
- M. Kirkpatrick, *Sexual selection and the evolution of female choice*, Evolution 36 (1982),
  1–12.
- A. Grafen, *Biological signals as handicaps*, J. Theor. Biol. 144 (1990), 517–546
  (not read; unverified).
- S. Siller, *A note on errors in Grafen's strategic handicap models*, J. Theor. Biol. 195
  (1998), 413–417, with a reply by A. Grafen.
- P. D. Taylor, *Altruism in viscous populations: an inclusive fitness model*, Evol. Ecol. 6
  (1992), 352–356 (not read; unverified).
- P. D. Taylor and S. A. Frank, *How to make a kin selection model*, J. Theor. Biol. 180 (1996),
  27–37.
- P. D. Taylor and A. J. Irwin, *Overlapping generations can promote altruistic behavior*,
  Evolution 54 (2000), 1135–1141.
- M. W. Feldman and L. L. Cavalli-Sforza, *Cultural and biological evolutionary processes,
  selection for a trait under complex transmission*, Theor. Popul. Biol. 9 (1976), 238–259.
- L. L. Cavalli-Sforza and M. W. Feldman, *Cultural Transmission and Evolution: A Quantitative
  Approach*, Princeton University Press, 1981 (not read; unverified).
- C. E. Walters, *Mathematical models for the frequency-dependent transmission of cultural
  traits*, doctoral thesis, Durham University, 2014.
- O. Shoval, H. Sheftel, G. Shinar, Y. Hart, O. Ramote, A. Mayo, E. Dekel, K. Kavanagh and
  U. Alon, *Evolutionary trade-offs, Pareto optimality, and the geometry of phenotype space*,
  Science 336 (2012), 1157–1160; read in the version first published online on 26 April 2012,
  pages 1–4.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.SocialSexualCulturalEvolutionWanted

/-! ## Charlesworth's weak-selection theorem in age-structured populations -/

/-- **Diploid age-structured renewal recursion.**

Fix $n$ alleles labelled $0, \dots, n-1$, a last reproductive age $\omega$, and for every ordered
genotype $(i, j)$ a real net-maternity schedule $x \mapsto \varphi_{ij}(x)$ on the ages
$x = 0, 1, 2, \dots$. A sequence of real vectors $G(t) = (G_0(t), \dots, G_{n-1}(t))$, indexed
by the times $t = 0, 1, 2, \dots$, with $G_k(t)$ read as the number of allele-$k$ gametes forming
the cohort born at time $t$, satisfies the recursion when for every time $t \ge \omega$ and every
allele $k$
$$G_k(t) = \sum_{x=1}^{\omega} \sum_{i=0}^{n-1} \sum_{j=0}^{n-1} \varphi_{ij}(x)
  \cdot \frac{G_i(t-x) \, G_j(t-x)}{\sum_{l=0}^{n-1} G_l(t-x)}
  \cdot \frac{[i = k] + [j = k]}{2},$$
where $[i = k]$ is $1$ when $i = k$ and $0$ otherwise. The vectors $G(t)$ with $t < \omega$ are
the initial cohorts and are not constrained.

Source: the recursion is a model chosen here. It keeps the features of the single-locus model that
B. Charlesworth, *Evolution in Age-Structured Populations*, 2nd ed., Cambridge University Press,
1994, Ch. 4, opening section, describes for the first study of the dynamics of selection with age
structure: demographic parameters for each genotype that change neither with time nor with
population density, and no difference between the sexes. Here time is discrete, the locus may carry
any number $n$ of alleles, the genotypes of each cohort are formed by random union of the gametes
that make it up, and each parent passes each of its two alleles with probability $1/2$.
-/
def IsAgeStructuredRenewal (n ω : ℕ) (φ : Fin n → Fin n → ℕ → ℝ) (G : ℕ → Fin n → ℝ) : Prop :=
  ∀ t, ω ≤ t → ∀ k, G t k =
    ∑ x ∈ Finset.Icc 1 ω, ∑ i, ∑ j,
      φ i j x * (G (t - x) i * G (t - x) j / ∑ l, G (t - x) l) *
        ((if i = k then 1 else 0) + (if j = k then 1 else 0)) / 2

/-- **Charlesworth's weak-selection theorem for age-structured populations, as a statement to
prove.**

Fix $n$ alleles labelled $0, \dots, n-1$ and a last reproductive age $\omega$. For a real
schedule $\varphi$ on the ages $x = 0, 1, 2, \dots$ define the Euler–Lotka sum
$L_\varphi(r) = \sum_{x=1}^{\omega} e^{-r x} \varphi(x)$ and the intrinsic rate
$\rho(\varphi)$: a fixed choice of a real root of $L_\varphi(r) = 1$, or a fixed but unspecified
real number when that equation has no real root. Let $f$ be a schedule with $f(x) \ge 0$ for
every age $x$ such that the ages $x \in \{1, \dots, \omega\}$ with $f(x) > 0$ have greatest
common divisor $1$, and let $\alpha_{ij}(x)$ be real numbers with
$\alpha_{ij}(x) = \alpha_{ji}(x)$ for all alleles $i, j$ and ages $x$. Put $r_0 = \rho(f)$ and,
for $a = 0, \dots, \omega - 1$, $v(a) = \sum_{y=a+1}^{\omega} e^{-r_0 (y - a)} f(y)$.

Call a sequence of real vectors $G(t) = (G_0(t), \dots, G_{n-1}(t))$, for $t = 0, 1, 2, \dots$,
a trajectory for the schedules $\varphi_{ij}$ when for every $t \ge \omega$ and every allele $k$
$$G_k(t) = \sum_{x=1}^{\omega} \sum_{i,j} \varphi_{ij}(x)
  \cdot \frac{G_i(t-x) \, G_j(t-x)}{\sum_{l} G_l(t-x)} \cdot \frac{[i = k] + [j = k]}{2},$$
where $[i = k]$ is $1$ when $i = k$ and $0$ otherwise, and define its reproductive-value-weighted
allele frequencies
$$\tilde p_k(t) = \frac{\sum_{a=0}^{\omega-1} v(a) \, G_k(t-a)}
  {\sum_{a=0}^{\omega-1} v(a) \sum_{l} G_l(t-a)},$$
with $t - a$ read as $0$ when $a > t$. Then:

1. every schedule $\varphi$ with $\varphi(x) \ge 0$ for every age $x$ and $\varphi(x) > 0$ for
   some $x \in \{1, \dots, \omega\}$ satisfies $L_\varphi(\rho(\varphi)) = 1$, and every real
   $r$ with $L_\varphi(r) = 1$ equals $\rho(\varphi)$;
2. there are $C > 0$ and $\varepsilon_0 > 0$ such that for every $\varepsilon \in
   (0, \varepsilon_0)$, writing $\varphi_{ij}(x) = f(x)(1 + \varepsilon \alpha_{ij}(x))$ and
   $r_{ij} = \rho(\varphi_{ij})$, every trajectory $G$ for the schedules $\varphi_{ij}$ with
   $G_k(t) > 0$ for all $t < \omega$ and all alleles $k$ admits a time $T$ such that for every
   $t \ge T$ and every allele $k$
   $$\Bigl| \tilde p_k(t+1) - \tilde p_k(t) - \tilde p_k(t) \Bigl( \sum_j \tilde p_j(t) r_{kj}
     - \sum_{i,j} \tilde p_i(t) \tilde p_j(t) r_{ij} \Bigr) \Bigr| \le C \varepsilon^2.$$

Source: S. Engen, R. Lande and B.-E. Sæther, *Reproductive value and fluctuating selection in an
age-structured population*, Genetics 183 (2009), 629–637, end of the section Stochastic evolution
without age structure and the section Stochastic evolution with age structure: with random mating,
density-independent growth and weak selection at every age, the Malthusian fitness of each allele is
close to a linear function of the allele frequencies, and this justifies Fisher's continuous-time
formula for allele-frequency change, the first form of their Equation 6, for the allele frequencies
weighted by reproductive value in a constant environment; they credit the rigorous proof to the 1980
and 1994 editions of Charlesworth's book (not read; unverified). Clause 2 is the discrete-time form
to prove here of that weak-selection result. The module cites it at B. Charlesworth, *Evolution in
Age-Structured Populations*, 2nd ed., Cambridge University Press, 1994, Ch. 4, Selection: dynamic
aspects (not read; unverified); the opening section of that chapter, which was read, asks whether
gene-frequency change in an age-structured population can be described by fixed parameters of the
genotypes, as fitnesses describe it when generations are discrete; the opening section of its Ch. 3
names B. Charlesworth, Theor. Popul. Biol. 1 (1970), 352–370 (not read; unverified), among the works
pointing out that a genotype has no fixed per-capita birth and death rates while selection is
changing the composition of the population. R. A. Fisher, *The Genetical Theory of Natural
Selection*, Clarendon Press, Oxford, 1930, Ch. II: on p. 26, in continuous time, the Malthusian
parameter is the only real root of the equation that sets the births of a lifetime, discounted at
that rate, equal to one; on p. 27 the reproductive value of an age is the present value, at the same
rate, of its future offspring. Clause 1 and the weights $v(a)$ are the discrete-time forms of these
notions chosen here. The read sources do not state clause 2 in discrete time or with explicit
constants; the constants $C$ and $\varepsilon_0$, the time $T$ and the choice of root are
formalization choices made here.
-/
theorem_wanted charlesworth_weak_selection_age_structured
    (n ω : ℕ) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hprim : ((Finset.Icc 1 ω).filter fun x => 0 < f x).gcd id = 1)
    (α : Fin n → Fin n → ℕ → ℝ) (hsym : ∀ i j x, α i j x = α j i x) :
    let lotka : (ℕ → ℝ) → ℝ → ℝ := fun φ r =>
      ∑ x ∈ Finset.Icc 1 ω, Real.exp (-(r * (x : ℝ))) * φ x
    let ρ : (ℕ → ℝ) → ℝ := fun φ => Classical.epsilon fun r => lotka φ r = 1
    let rv : ℕ → ℝ := fun a =>
      ∑ y ∈ Finset.Icc (a + 1) ω, Real.exp (-(ρ f * ((y : ℝ) - a))) * f y
    (∀ φ : ℕ → ℝ, (∀ x, 0 ≤ φ x) → (∃ x ∈ Finset.Icc 1 ω, 0 < φ x) →
      lotka φ (ρ φ) = 1 ∧ ∀ r : ℝ, lotka φ r = 1 → r = ρ φ) ∧
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      let φ : Fin n → Fin n → ℕ → ℝ := fun i j x => f x * (1 + ε * α i j x)
      let r : Fin n → Fin n → ℝ := fun i j => ρ (φ i j)
      ∀ G : ℕ → Fin n → ℝ, IsAgeStructuredRenewal n ω φ G → (∀ t < ω, ∀ k, 0 < G t k) →
        let p : ℕ → Fin n → ℝ := fun t k =>
          (∑ a ∈ Finset.range ω, rv a * G (t - a) k) /
            ∑ a ∈ Finset.range ω, rv a * ∑ l, G (t - a) l
        ∃ T : ℕ, ∀ t, T ≤ t → ∀ k,
          |p (t + 1) k - p t k -
              p t k * (∑ j, p t j * r k j - ∑ i, ∑ j, p t i * p t j * r i j)| ≤ C * ε ^ 2

/-! ## Hamilton's local mate competition -/

/-- **Hamilton's local-mate-competition theorem for diploid foundresses, as a statement to
prove.**

Let $n \ge 2$ foundresses found each patch. For proportions of sons $r'$ and $r$ let
$$w(r', r) = \frac{1 - r'}{2(1 - r)} + \frac{r'}{r' + (n-1) r}
  \cdot \frac{(1 - r') + (n-1)(1 - r)}{2(1 - r)}$$
be the relative fitness of a mutant foundress that produces the proportion $r'$ of sons on a
patch whose other $n - 1$ foundresses produce the proportion $r$ of sons, and let
$r^* = (n-1)/(2n)$. Then:

1. $0 < r^* < 1/2$ and $w(r^*, r^*) = 1$;
2. every $r' \in [0, 1]$ with $r' \ne r^*$ satisfies $w(r', r^*) < w(r^*, r^*)$;
3. every $r \in (0, 1)$ such that $w(r', r) \le w(r, r)$ for all $r' \in [0, 1]$ equals $r^*$.

Source: W. D. Hamilton, *Extraordinary sex ratios*, Science 156 (1967), 477–488. On p. 480, exactly
$n$ mated females settle on each host and rear equal broods, the offspring mate at random within the
host, and the inseminated daughters leave to compete for new hosts. On p. 481, for control of the
sex ratio that is not sex-linked, an approximate analysis with two types of female scores a female
by the inseminations her sons achieve plus the number of her daughters, against a population mean of
twice the proportion of females, and obtains the unbeatable proportion of sons $(n-1)/2n$ when
females settle at random. The fitness $w$ is that score for one mutant foundress among $n - 1$
residents, and $r^*$ is Hamilton's value. D. M. Shuker, I. Pen, A. B. Duncan, S. E. Reece and S. A.
West, *Sex ratios under asymmetrical local mate competition: theory and a test with parasitoid
wasps*, Am. Nat. 166 (2005), 301–316, p. 301, give the same value as the evolutionarily stable
proportion of sons for diploids. The read sources do not prove the strict inequality of clause 2 or
the uniqueness of clause 3, which are the form chosen here.
-/
theorem_wanted hamilton_lmc_diploid_ess (n : ℕ) (hn : 2 ≤ n) :
    let w : ℝ → ℝ → ℝ := fun r' r =>
      (1 - r') / (2 * (1 - r)) +
        r' / (r' + ((n : ℝ) - 1) * r) * ((1 - r') + ((n : ℝ) - 1) * (1 - r)) / (2 * (1 - r))
    let rStar : ℝ := ((n : ℝ) - 1) / (2 * n)
    0 < rStar ∧ rStar < 1 / 2 ∧ w rStar rStar = 1 ∧
    (∀ r' ∈ Set.Icc (0 : ℝ) 1, r' ≠ rStar → w r' rStar < w rStar rStar) ∧
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, (∀ r' ∈ Set.Icc (0 : ℝ) 1, w r' r ≤ w r r) → r = rStar

/-- **Hamilton's local-mate-competition sex ratio under haplodiploidy, as a statement to
prove.**

Let $n \ge 2$ foundresses found each patch, let $r \in (0, 1)$ be the resident proportion of
sons, and let a mutant allele act additively through the mother, a mother with $c$ copies of it
producing the proportion $r + c \delta / 2$ of sons. Label five types of mated females carrying
the mutant allele by $\tau = 1, \dots, 5$: a heterozygous female mated to a wild-type male, a
heterozygous female mated to a mutant male, a mutant homozygous female mated to a wild-type male,
a mutant homozygous female mated to a mutant male, and a wild-type homozygous female mated to a
mutant male. For these five types in this order put
$$(s_\tau)_\tau = \bigl(r + \tfrac{\delta}{2}, r + \tfrac{\delta}{2}, r + \delta, r + \delta,
  r\bigr), \quad (q_\tau)_\tau = \bigl(\tfrac12, \tfrac12, 1, 1, 0\bigr), \quad
  (\sigma_\tau)_\tau = (0, 1, 0, 1, 1),$$
the proportion of sons, the probability that an offspring receives the mutant allele from its
mother, and the number of mutant alleles in the stored sperm. Let
$$\mu_\tau = \frac{s_\tau q_\tau}{s_\tau + (n-1) r}, \quad
  d^{(0)}_\tau = (1 - s_\tau)(1 - q_\tau)(1 - \sigma_\tau), \quad
  d^{(2)}_\tau = (1 - s_\tau) q_\tau \sigma_\tau,$$
$$d^{(1)}_\tau = (1 - s_\tau) \bigl( q_\tau (1 - \sigma_\tau) + (1 - q_\tau) \sigma_\tau \bigr),$$
and let $K(\delta)$ be the real $5 \times 5$ matrix whose column $\tau$ is
$$\frac{1}{1 - r} \Bigl( d^{(1)}_\tau (1 - \mu_\tau), \; d^{(1)}_\tau \mu_\tau, \;
  d^{(2)}_\tau (1 - \mu_\tau), \; d^{(2)}_\tau \mu_\tau, \;
  \bigl( d^{(0)}_\tau + (n-1)(1-r) \bigr) \mu_\tau \Bigr).$$
Let $K_0 = K(0)$, let $K_1$ be the matrix of the derivatives of the entries of $K(\delta)$ at
$\delta = 0$, and let $r^* = (n-1)(2n-1) / (n(4n-1))$. Then:

1. there are vectors $u, v \in \mathbb{R}^5$ with all entries positive such that
   $u^{\mathsf T} K_0 = u^{\mathsf T}$ and $K_0 v = v$;
2. for all such $u$ and $v$, $u^{\mathsf T} K_1 v > 0$ holds if and only if $r < r^*$, and
   $u^{\mathsf T} K_1 v = 0$ holds if and only if $r = r^*$.

Source: D. M. Shuker and S. A. West, *Information constraints and the precision of adaptation: sex
ratio manipulation in wasps*, Proc. Natl. Acad. Sci. USA 101 (2004), 10363–10367, introduction,
third paragraph: with $N$ foundresses on a patch, the evolutionarily stable proportion of sons in a
haplodiploid species is $(N-1)(2N-1)/(N(4N-1))$, which they credit to W. D. Hamilton (1979), pp.
167–220, their ref. 14 (not read; unverified), and to P. D. Taylor and M. G. Bulmer, *Local mate
competition and the sex ratio*, J. Theor. Biol. 86 (1980), 409–419, their ref. 15
(not read; unverified). P. D. Taylor and S. A. Frank, *How to make a kin selection model*, J. Theor.
Biol. 180 (1996), 27–37: on p. 32 they credit the extension of Hamilton's 1967 problem to
haplodiploidy to the same two works, and in equations (25), (26) and (29), pp. 32–33, they take the
reproductive values as the dominant left eigenvector and the class frequencies as the dominant right
eigenvector of the offspring matrix, and the derivative of mean fitness as the left eigenvector
times the derivative of that matrix times the right one, which is the form of clauses 1 and 2. W. D.
Hamilton, *Extraordinary sex ratios*, Science 156 (1967), 477–488, pp. 484–485: Hamilton notes that
his argument for $(n-1)/2n$ need not hold exactly for an explicit genetic model, and his
deterministic simulation of a male-haploid model with $n = 2$ and two alleles places the unbeatable
proportion of sons between $0.205$ and $0.215$; at $n = 2$ the value $r^*$ is $3/14$, which lies in
that range. The five-type matrix $K(\delta)$ is the form of the life cycle chosen here, and the read
sources do not prove clauses 1 and 2 for it.
-/
theorem_wanted haplodiploid_lmc_singular_sex_ratio (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr₀ : 0 < r)
    (hr₁ : r < 1) :
    let K : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun δ => Matrix.of fun u τ =>
      let s : ℝ := ![r + δ / 2, r + δ / 2, r + δ, r + δ, r] τ
      let q : ℝ := ![1 / 2, 1 / 2, 1, 1, 0] τ
      let σ : ℝ := ![0, 1, 0, 1, 1] τ
      let μ : ℝ := s * q / (s + ((n : ℝ) - 1) * r)
      let d₀ : ℝ := (1 - s) * ((1 - q) * (1 - σ))
      let d₁ : ℝ := (1 - s) * (q * (1 - σ) + (1 - q) * σ)
      let d₂ : ℝ := (1 - s) * (q * σ)
      ![d₁ * (1 - μ), d₁ * μ, d₂ * (1 - μ), d₂ * μ, (d₀ + ((n : ℝ) - 1) * (1 - r)) * μ] u /
        (1 - r)
    let K₀ := K 0
    let K₁ : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => deriv (fun δ => K δ i j) 0
    let rStar : ℝ := ((n : ℝ) - 1) * (2 * n - 1) / (n * (4 * n - 1))
    (∃ u v : Fin 5 → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      Matrix.vecMul u K₀ = u ∧ Matrix.mulVec K₀ v = v) ∧
    ∀ u v : Fin 5 → ℝ, (∀ i, 0 < u i) → (∀ i, 0 < v i) →
      Matrix.vecMul u K₀ = u → Matrix.mulVec K₀ v = v →
        (0 < dotProduct u (Matrix.mulVec K₁ v) ↔ r < rStar) ∧
        (dotProduct u (Matrix.mulVec K₁ v) = 0 ↔ r = rStar)

/-! ## Kirkpatrick's two-locus sexual-selection model -/

/-- **Kirkpatrick's line-of-equilibria theorem, as a statement to prove.**

Consider a haploid population with a preference locus carrying alleles $P_1, P_2$ and a trait
locus carrying alleles $T_1, T_2$, and let $x_{ij} \ge 0$ be the frequency among zygotes of the
haplotype $P_i T_j$, for $i, j \in \{1, 2\}$. Let $0 < s < 1$, $a > 1/(1-s)$ and
$0 \le r \le 1/2$. Put $\nu_1 = 1$ and $\nu_2 = 1 - s$ (the probabilities that males with trait
$T_1$ or $T_2$ survive to mate), $\pi_{il} = a$ if $i = l = 2$ and $\pi_{il} = 1$ otherwise (the
relative readiness of a $P_i$ female to mate with a $T_l$ male),
$m_{kl} = x_{kl} \nu_l$ and $Z_i = \sum_{k,l} m_{kl} \pi_{il}$. One generation maps $x$ to $x'$
with
$$x'_{pq} = \sum_{i,j,k,l} x_{ij} \, \frac{m_{kl} \pi_{il}}{Z_i}
  \Bigl( \frac{1-r}{2} \bigl( [ij = pq] + [kl = pq] \bigr)
  + \frac{r}{2} \bigl( [il = pq] + [kj = pq] \bigr) \Bigr),$$
where $[ij = pq]$ is $1$ when $i = p$ and $j = q$ and $0$ otherwise, and so on. Write
$p_2 = x_{21} + x_{22}$ and $t_2 = x_{12} + x_{22}$ for the frequencies of $P_2$ and $T_2$, and
put
$$V_1 = \frac{s}{(a-1)(1-s)}, \quad V_2 = \frac{a s}{a - 1}, \quad
  \ell(p) = \frac{(a-1)(1-s) p - s}{s \bigl( a(1-s) - 1 \bigr)}.$$
Then:

1. $0 < V_1 < V_2 < 1$;
2. every $x$ with nonnegative entries summing to $1$, with $0 < t_2 < 1$ and with $x' = x$
   satisfies $V_1 < p_2 < V_2$ and $t_2 = \ell(p_2)$;
3. for every $p \in (V_1, V_2)$ there is an $x$ with nonnegative entries summing to $1$, with
   $x' = x$, $p_2 = p$ and $t_2 = \ell(p)$.

Source: M. Kirkpatrick, *Sexual selection and the evolution of female choice*, Evolution 36 (1982),
1–12. Pages 2–3 set up the model: haploid, autosomal preference and trait loci with two alleles
each; $T_2$ males survive with relative probability $1 - s$; $P_1$ females mate at random, while
$P_2$ females favor $T_2$ males by the factor $a$ (Kirkpatrick's $a_2$) and give them the share
$a t_2' / (t_1' + a t_2')$ of their matings, $t_j'$ being the frequency of $T_j$ among mature males;
a generation consists of viability selection on males, mating as in Table 1, p. 3, and
recombination. Equation (2), p. 4, gives the equilibria as a curve on which $t_2 = 0$ up to
$p_2 = V_1$, $t_2$ is linear in $p_2$ between $V_1$ and $V_2$, and $t_2 = 1$ beyond $V_2$; the line
through $(V_1, 0)$ and $(V_2, 1)$ is the graph of $\ell$. Page 4 also states that nonzero
equilibrium frequencies of the trait require $s < 1 - 1/a$, which is the hypothesis $a(1-s) > 1$
here. On pp. 4–5 every point of the curve is an equilibrium, neutrally stable along the curve; on p.
5 the linkage disequilibrium at equilibrium is the smaller root of the quadratic (3), which is
always feasible, and the curve does not depend on $r$. The generation map above is the form of that
life cycle chosen here, and clauses 2 and 3 describe the open middle segment of the curve.
-/
theorem_wanted kirkpatrick_line_of_equilibria (s a r : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1)
    (ha : 1 / (1 - s) < a) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) :
    let step : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun x =>
      let v : Fin 2 → ℝ := ![1, 1 - s]
      let pref : Fin 2 → Fin 2 → ℝ := fun i l => if i = 1 ∧ l = 1 then a else 1
      let m : Fin 2 → Fin 2 → ℝ := fun k l => x k l * v l
      let Z : Fin 2 → ℝ := fun i => ∑ k, ∑ l, m k l * pref i l
      fun p q => ∑ i, ∑ j, ∑ k, ∑ l, x i j * (m k l * pref i l / Z i) *
        ((1 - r) / 2 *
            ((if i = p ∧ j = q then 1 else 0) + (if k = p ∧ l = q then 1 else 0)) +
          r / 2 * ((if i = p ∧ l = q then 1 else 0) + (if k = p ∧ j = q then 1 else 0)))
    let V₁ := s / ((a - 1) * (1 - s))
    let V₂ := a * s / (a - 1)
    let ℓ : ℝ → ℝ := fun p₂ => ((a - 1) * (1 - s) * p₂ - s) / (s * (a * (1 - s) - 1))
    (0 < V₁ ∧ V₁ < V₂ ∧ V₂ < 1) ∧
    (∀ x : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ x i j) → ∑ i, ∑ j, x i j = 1 →
      0 < x 0 1 + x 1 1 → x 0 1 + x 1 1 < 1 → step x = x →
        V₁ < x 1 0 + x 1 1 ∧ x 1 0 + x 1 1 < V₂ ∧ x 0 1 + x 1 1 = ℓ (x 1 0 + x 1 1)) ∧
    ∀ p₂ : ℝ, V₁ < p₂ → p₂ < V₂ → ∃ x : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ x i j) ∧
      ∑ i, ∑ j, x i j = 1 ∧ x 1 0 + x 1 1 = p₂ ∧ x 0 1 + x 1 1 = ℓ p₂ ∧ step x = x

/-! ## Grafen's handicap signalling theorem -/

/-- **Honest signalling equilibrium.**

Let $w(a, p, q)$ be the fitness of a signaller of quality $q$ that sends the signal level $a$
and receives the response $p$, all three real. A pair of real functions $(A, P)$, where $A$ maps
a quality to a signal level and $P$ maps a signal level to a response, is an honest signalling
equilibrium on the quality range $[q_0, q_1]$ when:

1. $P(a) \in [q_0, q_1]$ for every $a \ge 0$;
2. for every $q \in [q_0, q_1]$: $A(q) \ge 0$, $P(A(q)) = q$, and
   $w(a, P(a), q) \le w(A(q), q, q)$ for every $a \ge 0$.

Source: S. Siller, *A note on errors in Grafen's strategic handicap models*, J. Theor. Biol. 195
(1998), 413–417, p. 415: in the basic signalling model of Grafen's paper on biological signals
(Siller's Grafen 1990b), a signaller of quality $q$ that signals at level $a$ and is perceived as
$p$ has fitness $w(a, p, q)$, and the equilibrium advertising function is a right inverse of the
perception function, so that the signal $A(q)$ is perceived as $q$. The best-reply condition of item
2, the range $[q_0, q_1]$ of qualities and responses and the restriction to signals $a \ge 0$ are
formalization choices made here. The model is that of Appendix 2 of A. Grafen, *Biological signals
as handicaps*, J. Theor. Biol. 144 (1990), 517–546, as cited by Siller on p. 415
(not read; unverified).
-/
def IsHonestSignallingEquilibrium (w : ℝ → ℝ → ℝ → ℝ) (q₀ q₁ : ℝ) (A P : ℝ → ℝ) : Prop :=
  (∀ a, 0 ≤ a → P a ∈ Set.Icc q₀ q₁) ∧
    ∀ q ∈ Set.Icc q₀ q₁, 0 ≤ A q ∧ P (A q) = q ∧ ∀ a, 0 ≤ a → w a (P a) q ≤ w (A q) q q

/-- **Grafen's handicap principle, existence of honest signalling, as a statement to prove.**

Let $w(a, p, q)$ be a continuously differentiable real function on $\mathbb{R}^3$, the fitness of
a signaller of quality $q$ that sends the signal level $a$ and receives the response $p$, and
write $w_1 = \partial w / \partial a$ and $w_2 = \partial w / \partial p$. Assume that
$w_1 < 0$ and $w_2 > 0$ everywhere, that $q \mapsto w_1(a, p, q) / w_2(a, p, q)$ is strictly
increasing on $\mathbb{R}$ for all fixed $a$ and $p$, and that there is a real $M$ with
$-w_2(a, p, q) / w_1(a, p, q) \le M$ for all $a, p, q$. Let $q_0 < q_1$. Then there are real
functions $A$ and $P$ such that:

1. $A(q_0) = 0$ and $A$ is strictly increasing on $[q_0, q_1]$;
2. for every $q \in [q_0, q_1]$ the derivative of $A$ at $q$ relative to $[q_0, q_1]$ (one-sided
   at the endpoints) is $-w_2(A(q), q, q) / w_1(A(q), q, q)$;
3. $P(a) \in [q_0, q_1]$ for every $a \ge 0$, and for every $q \in [q_0, q_1]$: $A(q) \ge 0$,
   $P(A(q)) = q$, and $w(a, P(a), q) \le w(A(q), q, q)$ for every $a \ge 0$.

Source: S. Siller, *A note on errors in Grafen's strategic handicap models*, J. Theor. Biol. 195
(1998), 413–417, p. 415. In Grafen's basic signalling model, under the conditions $w_1 < 0$,
$w_2 > 0$ and $w_1 / w_2$ increasing in $q$, the equilibrium perception function solves the
differential equation $P' = -w_1 / w_2$ along the diagonal, starting from the lowest quality at the
lowest signal, and the advertising function is its right inverse. Siller exhibits fitness functions
that meet these conditions but for which the solution blows up at a finite signal, or for which no
right inverse covers every quality, and he states that an inverse exists over any range of qualities
when $-w_1 / w_2 \ge e_1 / (a - a_{\min} + e_2)$ for some $e_1, e_2 > 0$, as happens when
$-w_1 / w_2$ stays bounded away from $0$. The bound $M$ here gives $-w_1 / w_2 \ge 1 / M$, a
condition of that kind; clause 2 is Siller's differential equation written for $A$, and the
normalization $A(q_0) = 0$ is his starting condition with the lowest signal taken to be $0$. The
existence of the equilibrium is the claim of Appendix 2 of A. Grafen, *Biological signals as
handicaps*, J. Theor. Biol. 144 (1990), 517–546, as cited by Siller on p. 415
(not read; unverified); in the reply printed with Siller's note, Grafen accepts the corrections and
says that for this paper they add a biological point without changing the general argument. The
requirement that every response lies in $[q_0, q_1]$ is a formalization choice made here.
-/
theorem_wanted grafen_honest_signalling_exists (w : ℝ → ℝ → ℝ → ℝ)
    (hw : ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ => w x.1 x.2.1 x.2.2)
    (hcost : ∀ a p q, deriv (fun a' => w a' p q) a < 0)
    (hbenefit : ∀ a p q, 0 < deriv (fun p' => w a p' q) p)
    (hcross : ∀ a p,
      StrictMono fun q => deriv (fun a' => w a' p q) a / deriv (fun p' => w a p' q) p)
    (hbound : ∃ M : ℝ, ∀ a p q,
      -(deriv (fun p' => w a p' q) p / deriv (fun a' => w a' p q) a) ≤ M)
    (q₀ q₁ : ℝ) (hq : q₀ < q₁) :
    ∃ A P : ℝ → ℝ, A q₀ = 0 ∧ StrictMonoOn A (Set.Icc q₀ q₁) ∧
      (∀ q ∈ Set.Icc q₀ q₁, HasDerivWithinAt A
        (-(deriv (fun p' => w (A q) p' q) q / deriv (fun a' => w a' q q) (A q)))
        (Set.Icc q₀ q₁) q) ∧
      IsHonestSignallingEquilibrium w q₀ q₁ A P

/-- **Grafen's handicap principle, honest signals are costly, as a statement to prove.**

Let $w(a, p, q)$ be a continuously differentiable real function on $\mathbb{R}^3$, the fitness of
a signaller of quality $q$ that sends the signal level $a$ and receives the response $p$, with
$w_1 = \partial w / \partial a < 0$ and $w_2 = \partial w / \partial p > 0$ everywhere. Let
$q_0, q_1$ be real and let $A$ and $P$ be real functions such that $A$ is differentiable at
every point of $(q_0, q_1)$, $P(a) \in [q_0, q_1]$ for every $a \ge 0$, and for every
$q \in [q_0, q_1]$: $A(q) \ge 0$, $P(A(q)) = q$, and $w(a, P(a), q) \le w(A(q), q, q)$ for every
$a \ge 0$. Then:

1. $w_1(A(q), q, q) \, A'(q) + w_2(A(q), q, q) = 0$ for every $q \in (q_0, q_1)$;
2. $A$ is strictly increasing on $[q_0, q_1]$;
3. every $q \in (q_0, q_1]$ satisfies $0 < A(q)$ and $w(A(q), q, q) < w(0, q, q)$.

Source: S. Siller, *A note on errors in Grafen's strategic handicap models*, J. Theor. Biol. 195
(1998), 413–417. On pp. 413–414 Siller describes the strategic handicap principle, of which Grafen's
two 1990 papers give an account, as the claim that a signalling strategy is evolutionarily stable
only if, for every signaller, the marginal cost of a higher signal outweighs the marginal benefit it
would bring. On p. 415 he writes the equilibrium condition of Grafen's basic model as
$P' = -w_1 / w_2$ for the perception function $P$, whose right inverse is the advertising function;
clause 1 is that condition written for $A$. Clauses 2 and 3 are formalization choices made here;
clause 3, that every honest signal above the lowest quality is positive and costs fitness against
the zero signal, expresses the costliness that the strategic handicap principle asserts, for which
Siller, p. 413, cites A. Grafen, *Biological signals as handicaps*, J. Theor. Biol. 144 (1990),
517–546 (not read; unverified). The hypotheses in the form above are formalization choices made
here.
-/
theorem_wanted grafen_honest_signals_costly (w : ℝ → ℝ → ℝ → ℝ)
    (hw : ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ => w x.1 x.2.1 x.2.2)
    (hcost : ∀ a p q, deriv (fun a' => w a' p q) a < 0)
    (hbenefit : ∀ a p q, 0 < deriv (fun p' => w a p' q) p)
    (q₀ q₁ : ℝ) (A P : ℝ → ℝ)
    (hAd : ∀ q ∈ Set.Ioo q₀ q₁, DifferentiableAt ℝ A q)
    (heq : IsHonestSignallingEquilibrium w q₀ q₁ A P) :
    (∀ q ∈ Set.Ioo q₀ q₁,
      deriv (fun a' => w a' q q) (A q) * deriv A q + deriv (fun p' => w (A q) p' q) q = 0) ∧
    StrictMonoOn A (Set.Icc q₀ q₁) ∧
    ∀ q ∈ Set.Ioc q₀ q₁, 0 < A q ∧ w (A q) q q < w 0 q q

/-! ## Taylor's cancellation theorem for viscous populations -/

/-- **Taylor's cancellation theorem for viscous populations, as a statement to prove.**

Let $N \ge 1$ adults live on each patch of an infinite-island model, let $b$ and $c$ be the
benefit and the cost of altruism, and let $x_0$ be the population mean altruism level, with
$1 + (b - c) x_0 > 0$. For a dispersal probability $d$ put
$$F(d) = \frac{(1 - d)^2}{N - (N - 1)(1 - d)^2}$$
and let
$$W_d(x, y, z) = \frac{(1 - d)(1 - c x + b y)}{(1 - d)(1 + (b - c) z) + d (1 + (b - c) x_0)}
  + \frac{d (1 - c x + b y)}{1 + (b - c) x_0}$$
be the expected number of adult offspring of a focal adult with altruism level $x$ whose
patch-mates have mean altruism level $y$, on a patch with mean altruism level $z$. Then:

1. for every $d \in (0, 1]$, the number $F = F(d)$ satisfies $0 \le F < 1$,
   $F = (1 - d)^2 \bigl( 1/N + (1 - 1/N) F \bigr)$ and
   $$\frac{\partial W_d}{\partial x} + F \frac{\partial W_d}{\partial y}
     + \Bigl( \frac{1}{N} + \Bigl( 1 - \frac{1}{N} \Bigr) F \Bigr) \frac{\partial W_d}{\partial z}
     = -\frac{c (1 - F)}{1 + (b - c) x_0},$$
   with the partial derivatives taken at $x = y = z = x_0$;
2. the function $d \mapsto F(d)$ is strictly decreasing on $(0, 1]$.

Source: P. D. Taylor and A. J. Irwin, *Overlapping generations can promote altruistic behavior*,
Evolution 54 (2000), 1135–1141. On p. 1135 they report that in a class of simple population
structures the benefits of altruism and the competition these benefits cause balance exactly, so
that what remains of the actor's inclusive fitness is its direct effect on itself, a result they
credit to work that includes P. D. Taylor, *Altruism in viscous populations: an inclusive fitness
model*, Evol. Ecol. 6 (1992), 352–356 (not read; unverified). On p. 1136, in an asexual haploid
island model with $N$ breeders per patch and breeder survival $s$, equations (1)–(5) reduce the
condition for altruism, when generations do not overlap ($s = 0$), to the benefit that the altruist
itself receives exceeding its cost, the benefit to relatives being cancelled by the competition from
the extra offspring; they credit the analytic verification of this case, for patch-structured
populations and for a one-dimensional lattice, to two 1992 papers of Taylor, one of them Taylor
(1992) above. With $s = 0$ and no cost of dispersal, the relatedness $r$ of their equation (2) to a
random breeder of the patch, the actor included, satisfies $r = 1/N + (1 - 1/N) F(d)$. P. D. Taylor
and S. A. Frank, *How to make a kin selection model*, J. Theor. Biol. 180 (1996), 27–37, pp. 27–28,
equations (1)–(3): the direct-fitness method differentiates the fitness of a focal individual
through its own phenotype and that of its neighbours and replaces the phenotypic slopes by
relatednesses, which is how the left-hand side of clause 1 is built. The fitness $W_d$, in which the
benefit goes to patch-mates only, and clause 2 are formalization choices made here; the read sources
do not state clause 1 for $W_d$.
-/
theorem_wanted taylor_viscous_population_cancellation (N : ℕ) (hN : 0 < N) (b c x₀ : ℝ)
    (hf : 0 < 1 + (b - c) * x₀) :
    let rel : ℝ → ℝ := fun d => (1 - d) ^ 2 / ((N : ℝ) - ((N : ℝ) - 1) * (1 - d) ^ 2)
    let W : ℝ → ℝ → ℝ → ℝ → ℝ := fun d x y z =>
      (1 - d) * (1 - c * x + b * y) /
          ((1 - d) * (1 + (b - c) * z) + d * (1 + (b - c) * x₀)) +
        d * (1 - c * x + b * y) / (1 + (b - c) * x₀)
    (∀ d ∈ Set.Ioc (0 : ℝ) 1,
      let F := rel d
      0 ≤ F ∧ F < 1 ∧ F = (1 - d) ^ 2 * (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * F) ∧
        deriv (fun x => W d x x₀ x₀) x₀ +
            F * deriv (fun y => W d x₀ y x₀) x₀ +
            (1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * F) * deriv (fun z => W d x₀ x₀ z) x₀ =
          -(c * (1 - F)) / (1 + (b - c) * x₀)) ∧
    StrictAntiOn rel (Set.Ioc 0 1)

/-! ## Cavalli-Sforza and Feldman's cultural transmission thresholds -/

/-- **Cavalli-Sforza and Feldman's threshold theorem, as a statement to prove.**

Let $u \in [0, 1]$ be the adult frequency of a dichotomous cultural trait $H$, the other state
being $h$. Parents pair at random; the child of an $H \times H$ pair acquires $H$ with
probability $1$, of an $h \times h$ pair with probability $0$, of a pair with an $H$ mother and an
$h$ father with probability $b_2$, and of a pair with an $h$ mother and an $H$ father with
probability $b_1$; with probability $f$ the child instead copies a random adult of the parental
generation; finally carriers of $H$ survive with relative viability $1 - s$. Assume
$b_2, b_1, f \in [0, 1]$ and $s < 1$, and let
$$T(u) = u^2 + (b_2 + b_1) u (1 - u), \quad g(u) = (1 - f) T(u) + f u, \quad
  \Phi(u) = \frac{(1 - s) g(u)}{1 - s g(u)},$$
$$\rho_0 = (1 - s) \bigl( (1 - f)(b_2 + b_1) + f \bigr), \quad
  \rho_1 = \frac{(1 - f)(2 - (b_2 + b_1)) + f}{1 - s}, \quad
  u^* = \frac{\rho_0 - 1}{(\rho_0 - 1) + (1 - s)(\rho_1 - 1)},$$
and write $\Phi^t$ for the $t$-th iterate of $\Phi$. Then:

1. $\Phi$ maps $[0, 1]$ into $[0, 1]$, $\Phi(0) = 0$ and $\Phi(1) = 1$;
2. $\rho_0 > 1$ and $\rho_1 > 1$ do not both hold;
3. if $\rho_0 > 1$, then $\Phi^t(u) \to 1$ as $t \to \infty$ for every $u \in (0, 1]$;
4. if $\rho_1 > 1$, then $\Phi^t(u) \to 0$ as $t \to \infty$ for every $u \in [0, 1)$;
5. if $\rho_0 < 1$ and $\rho_1 < 1$, then $u^* \in (0, 1)$, $\Phi(u^*) = u^*$, $\Phi^t(u) \to 0$
   for every $u \in [0, u^*)$ and $\Phi^t(u) \to 1$ for every $u \in (u^*, 1]$.

Source: M. W. Feldman and L. L. Cavalli-Sforza, *Cultural and biological evolutionary processes,
selection for a trait under complex transmission*, Theor. Popul. Biol. 9 (1976), 238–259, Section 6.
Table II, p. 250, gives the probability that a child acquires the trait for each ordered pair of
parental phenotypes; with selection on the trait, the recursion (34), p. 251, for its frequency
involves the two mixed-pair probabilities only through their sum, and when that recursion is
increasing and like parents do not transmit faithfully it has one or three interior equilibria, the
outer ones stable and the middle one unstable and separating their domains of attraction (p. 251).
In their Kuru case, pp. 252–253, like parents transmit faithfully and mixed pairs always pass the
trait on; in their notation, where the trait multiplies viability by $1 + s$, the trait spreads
through the population when $-1/2 < s < 0$, and when $s < -1/2$ both $0$ and $1$ are stable,
separated by the unstable equilibrium $-(1 + 2s)/s^2$. C. E. Walters, *Mathematical models for the
frequency-dependent transmission of cultural traits*, doctoral thesis, Durham University, 2014,
Section 1.4, pp. 12–13, describes the vertical-transmission model of L. L. Cavalli-Sforza and M. W.
Feldman, *Cultural Transmission and Evolution: A Quantitative Approach*, Princeton University Press,
1981, for a trait with two states and the four ordered mother–father pairings, and reports an
analytic stability result for it in the book; that book is credited as cited there
(not read; unverified). The oblique copying with probability $f$, selection after transmission, the
restriction to faithful transmission between like parents, the closed forms of $\rho_0$, $\rho_1$
and $u^*$ and the clauses in the generality above are formalization choices made here; the read
sources do not prove them.
-/
theorem_wanted cavalli_sforza_feldman_threshold (b₂ b₁ f s : ℝ) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (hf : f ∈ Set.Icc (0 : ℝ) 1) (hs : s < 1) :
    let F : ℝ → ℝ := fun u =>
      let T := u ^ 2 + (b₂ + b₁) * u * (1 - u)
      let g := (1 - f) * T + f * u
      (1 - s) * g / (1 - s * g)
    let ρ₀ := (1 - s) * ((1 - f) * (b₂ + b₁) + f)
    let ρ₁ := ((1 - f) * (2 - (b₂ + b₁)) + f) / (1 - s)
    let uStar := (ρ₀ - 1) / ((ρ₀ - 1) + (1 - s) * (ρ₁ - 1))
    (∀ u ∈ Set.Icc (0 : ℝ) 1, F u ∈ Set.Icc (0 : ℝ) 1) ∧ F 0 = 0 ∧ F 1 = 1 ∧
    ¬ (1 < ρ₀ ∧ 1 < ρ₁) ∧
    (1 < ρ₀ → ∀ u ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun t : ℕ => F^[t] u) atTop (𝓝 1)) ∧
    (1 < ρ₁ → ∀ u ∈ Set.Ico (0 : ℝ) 1, Tendsto (fun t : ℕ => F^[t] u) atTop (𝓝 0)) ∧
    (ρ₀ < 1 → ρ₁ < 1 → uStar ∈ Set.Ioo (0 : ℝ) 1 ∧ F uStar = uStar ∧
      (∀ u ∈ Set.Ico 0 uStar, Tendsto (fun t : ℕ => F^[t] u) atTop (𝓝 0)) ∧
      ∀ u ∈ Set.Ioc uStar 1, Tendsto (fun t : ℕ => F^[t] u) atTop (𝓝 1))

/-! ## Shoval–Alon Pareto archetype theorem -/

/-- **Pareto optimality.**

Let $P_i$, for $i$ in an index set $I$, be real-valued functions on a set $V$, read as the
performances of the phenotypes in $V$ at the tasks $i$. A phenotype $v \in V$ is Pareto optimal
when there is no $w \in V$ with $P_i(v) \le P_i(w)$ for every $i \in I$ and $P_i(v) < P_i(w)$
for some $i \in I$.

Source: O. Shoval, H. Sheftel, G. Shinar, Y. Hart, O. Ramote, A. Mayo, E. Dekel, K. Kavanagh and U.
Alon, *Evolutionary trade-offs, Pareto optimality, and the geometry of phenotype space*, Science 336
(2012), 1157–1160, page 1 of the version first published online on 26 April 2012: they borrow the
Pareto front from economics and engineering as the set of phenotypes that no other phenotype
outperforms at every task simultaneously. The definition above uses the strict form of domination,
by a phenotype at least as good at every task and better at one; that choice is made here.
-/
def IsParetoOptimal {ι V : Type*} (P : ι → V → ℝ) (v : V) : Prop :=
  ¬ ∃ w, (∀ i, P i v ≤ P i w) ∧ ∃ i, P i v < P i w

/-- **Shoval–Alon Pareto archetype theorem, as a statement to prove.**

Let $k \ge 1$ tasks have archetypes $c_1, \dots, c_k \in \mathbb{R}^d$, let $M$ be a symmetric
positive-definite real $d \times d$ matrix, write $\|y\|_M = \sqrt{y^{\mathsf T} M y}$ for
$y \in \mathbb{R}^d$, let $g_1, \dots, g_k$ be real functions each strictly decreasing on
$[0, \infty)$, and let the performance of a phenotype $v \in \mathbb{R}^d$ at task $i$ be
$P_i(v) = g_i(\|v - c_i\|_M)$. Call $v$ Pareto optimal when there is no $w \in \mathbb{R}^d$
with $P_i(v) \le P_i(w)$ for every $i$ and $P_i(v) < P_i(w)$ for some $i$. Let $H$ be the
convex hull of $\{c_1, \dots, c_k\}$. Then:

1. the set of Pareto-optimal phenotypes is $H$;
2. for every $v \notin H$ there is $w \in H$ with $P_i(v) < P_i(w)$ for every $i$;
3. for every function $G : \mathbb{R}^k \to \mathbb{R}$ that is strictly increasing (that is,
   $G(y) < G(y')$ whenever $y \le y'$ componentwise and $y \ne y'$), every $v$ that maximizes
   $v \mapsto G(P_1(v), \dots, P_k(v))$ over $\mathbb{R}^d$ lies in $H$.

Source: O. Shoval, H. Sheftel, G. Shinar, Y. Hart, O. Ramote, A. Mayo, E. Dekel, K. Kavanagh and U.
Alon, *Evolutionary trade-offs, Pareto optimality, and the geometry of phenotype space*, Science 336
(2012), 1157–1160, read in the version first published online on 26 April 2012. On page 1 they
assume that each task has a single best phenotype, its archetype, and that the performance at a task
decreases with the distance to its archetype in an inner-product norm given by a positive-definite
matrix $M$; with two tasks the front reduces to the segment joining the archetypes, since projecting
a phenotype that lies off the segment onto it brings it closer to both archetypes. Page 1 also says
that the front contains the optima of every fitness function that increases with the performance at
each task. On page 2, with more tasks, the front is the polytope spanned by the archetypes, a
polygon or a polyhedron, that is, their convex hull. Clause 1 is that statement; clause 2 extends
the projection argument of page 1 to any number of tasks and clause 3 restates the remark on fitness
functions, both in the form chosen here. Beyond two tasks the main text defers to its supplementary
material, which was not read.
-/
theorem_wanted shoval_alon_pareto_archetypes (d k : ℕ) (hk : 0 < k)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosDef) (arch : Fin k → Fin d → ℝ)
    (g : Fin k → ℝ → ℝ) (hg : ∀ i, StrictAntiOn (g i) (Set.Ici 0)) :
    let normM : (Fin d → ℝ) → ℝ := fun x => Real.sqrt (dotProduct x (Matrix.mulVec M x))
    let P : Fin k → (Fin d → ℝ) → ℝ := fun i v => g i (normM (v - arch i))
    {v | IsParetoOptimal P v} = convexHull ℝ (Set.range arch) ∧
    (∀ v ∉ convexHull ℝ (Set.range arch),
      ∃ w ∈ convexHull ℝ (Set.range arch), ∀ i, P i v < P i w) ∧
    ∀ G : (Fin k → ℝ) → ℝ, StrictMono G →
      ∀ v, (∀ w, G (fun i => P i w) ≤ G (fun i => P i v)) → v ∈ convexHull ℝ (Set.range arch)

end WantedExt.Biology.SocialSexualCulturalEvolutionWanted
