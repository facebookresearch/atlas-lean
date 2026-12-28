/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.WrightFisher
public import MathlibExt.Probability.Causality.MissingData.GaussianSelection
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Selection limits and phenotypic drift

Target statements for two theorems of quantitative genetics.

1. **Multi-locus truncation-selection limit and optimal proportion.** For an additive trait under
   truncation selection of intensity $i$ in a population of effective size $N$, the expected
   total response until fixation, computed from Kimura's fixation probabilities and summed over
   loci, is $R_\infty = 2 N R_1 + o(i)$ as $i \to 0$, where $R_1 = i h^2 \sigma_P$ is the
   expected response in the first generation. When $N$ is proportional to the selected
   proportion, $2 N R_1$ is strictly largest when half of the population is selected. The
   one-allele form of the first claim is stated on the page
   *Robertson's limit of artificial selection*.
2. **Lande's phenotypic drift and peak-shift theorem.** For the diffusion of the mean phenotype
   $\bar z$ with drift $G \, (\ln \bar W)'(\bar z)$ and infinitesimal variance $G / N_e$, where
   $G$ is the additive genetic variance, $\bar W$ the mean fitness and $N_e$ the effective
   population size, the stationary density is proportional to $\bar W^{2 N_e}$, and the
   expected time to drift from an adaptive peak across a fitness valley is asymptotic, as
   $N_e \to \infty$, to
   $$\frac{2 \pi}{G \sqrt{-(\ln \bar W)''(\text{peak}) \, (\ln \bar W)''(\text{valley})}}
     \left( \frac{\bar W(\text{peak})}{\bar W(\text{valley})} \right)^{2 N_e}.$$

The diffusion of the second statement enters only through its Kolmogorov equations: the
stationary density through the stationary Fokker–Planck equation, and the expected passage time
through the backward boundary-value problem $L T = -1$ that characterizes it, where $L$ is the
backward generator. The stochastic differential equation itself is not formalized.

## References

- A. Robertson, *A theory of limits in artificial selection*, Proc. R. Soc. Lond. B 153 (1960),
  234–249.
- M. Kimura, *On the probability of fixation of mutant genes in a population*, Genetics 47
  (1962), 713–719.
- R. Lande, *Natural selection and random genetic drift in phenotypic evolution*, Evolution 30
  (1976), 314–334.
- R. Lande, *Expected time for random genetic drift of a population between stable phenotypic
  states*, Proc. Natl. Acad. Sci. USA 82 (1985), 7641–7645.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open MathlibExt.Biology.PopulationGenetics.Diffusion (kimuraFixation)
open MathlibExt.Probability.Causality.MissingData (inverseMillsRatio)

namespace WantedExt.Biology.SelectionLimitsPhenotypicDriftWanted

/-! ## Multi-locus truncation-selection limit and optimal proportion -/

/-- **Multi-locus truncation-selection limit and optimal proportion, as a statement to prove.**

Let $K$ be a finite set of loci. For each locus $k \in K$ let $a_k$ be a real number, the effect
of the favored allele (half the difference between the two homozygotes), and let
$p_k \in (0, 1)$ be its initial frequency. Assume that $a_k \neq 0$ for at least one $k$, and
let $\sigma_P > 0$ (the phenotypic standard deviation), $N > 0$ (the effective population size)
and $M > 0$ be real numbers.

For real numbers $S$ and $p$, Kimura's fixation probability is $u(S, p) = p$ if $S = 0$, and
$$u(S, p) = \frac{1 - e^{-2 S p}}{1 - e^{-2 S}} \quad \text{if } S \neq 0.$$
For a real selection intensity $i$, the expected total response until fixation and the expected
response in the first generation are
$$R_\infty(i) = \sum_{k \in K} 2 a_k \left( u\left( 2 N \frac{i a_k}{\sigma_P}, p_k \right)
  - p_k \right), \qquad R_1(i) = i \cdot \frac{V_A}{\sigma_P^2} \cdot \sigma_P,$$
where $V_A = \sum_{k \in K} 2 p_k (1 - p_k) a_k^2$ is the additive genetic variance. Let
$\varphi(t) = e^{-t^2 / 2} / \sqrt{2 \pi}$ be the standard normal density, let
$\Phi(t) = \int_{-\infty}^t \varphi(s) \, ds$ be the standard normal distribution function, and
let $\lambda(t) = \varphi(t) / \Phi(t)$ be the inverse Mills ratio. Then:

1. $R_\infty(i) - 2 N R_1(i) = o(i)$ as $i \to 0$, that is, for every $c > 0$ the bound
   $|R_\infty(i) - 2 N R_1(i)| \le c \, |i|$ holds for all $i$ in some neighborhood of $0$;
2. for every real $x \neq 0$,
   $$2 M \Phi(-x) \, R_1(\lambda(-x)) < 2 M \Phi(0) \, R_1(\lambda(0)).$$

In part 2, $\Phi(-x)$ is the proportion selected by truncating a standard normal score at $x$,
$\lambda(-x)$ is the resulting selection intensity, and $M \Phi(-x)$ plays the role of an
effective population size proportional to the selected proportion. The one-allele form of
part 1 is stated on the page *Robertson's limit of artificial selection*.

Source: A. Robertson, *A theory of limits in artificial selection*, Proc. R. Soc. Lond. B 153
(1960), 234–249. Under selection of intensity $i$ on a measured trait with phenotypic standard
deviation $\sigma$, an allele whose two homozygotes differ by $a$ on the measured scale has
selective advantage $i a / \sigma$, and with no interaction between loci the limit is the sum of
the contributions of single loci (p. 243). For additive alleles and small $N i$, the total gain
of the mean is about $2 N$ times its first-generation gain (pp. 243–244; summary item (3),
p. 234). If a fixed number of individuals is measured and a proportion of them is kept
as the $N$ parents, then $N i$ is that number times the standard normal density at the
truncation point, which peaks when one half is kept, so the limit is then highest (pp. 246–247;
summary item (7), p. 234). The formula for $u$ is the fixation probability under genic selection
of M. Kimura, *On the probability of fixation of mutant genes in a population*, Genetics 47
(1962), 713–719, p. 715, equations (7) to (10), with $S = 2 N s$ for a selective advantage $s$
of each copy of the allele. The little-o form of part 1 and the strict inequality of part 2 at
every $x \neq 0$ are this statement's own formulation of these first-order results. -/
theorem_wanted multilocus_truncation_selection_limit {ι : Type*} [Fintype ι] (a p : ι → ℝ)
    (hp : ∀ k, p k ∈ Set.Ioo 0 1) (ha : ∃ k, a k ≠ 0) (σP N M : ℝ) (hσP : 0 < σP)
    (_hN : 0 < N) (hM : 0 < M) :
    let selectionLimit : ℝ → ℝ := fun i =>
      ∑ k, 2 * a k * (kimuraFixation (2 * N * (i * a k / σP)) (p k) - p k)
    let firstGenerationResponse : ℝ → ℝ := fun i =>
      i * ((∑ k, 2 * p k * (1 - p k) * a k ^ 2) / σP ^ 2) * σP
    (fun i : ℝ => selectionLimit i - 2 * N * firstGenerationResponse i)
        =o[𝓝 0] (fun i : ℝ => i) ∧
    ∀ x : ℝ, x ≠ 0 →
      2 * (M * cdf (gaussianReal 0 1) (-x)) *
          firstGenerationResponse (inverseMillsRatio (-x)) <
        2 * (M * cdf (gaussianReal 0 1) (-0)) *
          firstGenerationResponse (inverseMillsRatio (-0))

/-! ## Lande's phenotypic peak-shift and genetic drift diffusion theorem -/

/-- **Lande's phenotypic drift and peak-shift theorem, as a statement to prove.**

Let $G > 0$ (the additive genetic variance) and let $W : \mathbb{R} \to \mathbb{R}$ (the mean
fitness as a function of the mean phenotype) be positive and twice continuously differentiable.
Write $\ell(z) = \ln W(z)$. Derivatives at points of non-differentiability, and integrals of
non-integrable functions, are taken to be $0$. For a real number $N_e$ (the effective population
size) and functions $\varphi, u : \mathbb{R} \to \mathbb{R}$, the stationary Fokker–Planck
operator and the backward generator of the diffusion of the mean phenotype with drift
$G \, \ell'(z)$ and infinitesimal variance $G / N_e$ are
$$(F_{N_e} \varphi)(z) = \frac{G}{2 N_e} \varphi''(z)
  - \frac{d}{dz} \bigl( G \, \ell'(z) \, \varphi(z) \bigr), \qquad
  (L_{N_e} u)(z) = \frac{G}{2 N_e} u''(z) + G \, \ell'(z) \, u'(z),$$
and, for real numbers $\beta$ and $x$, the expected passage time from $x$ to $\beta$ is
$$T_{N_e, \beta}(x) = \frac{2 N_e}{G} \int_x^\beta W(y)^{-2 N_e}
  \left( \int_{(-\infty, y]} W(w)^{2 N_e} \, dw \right) dy,$$
where $\int_x^\beta$ means $-\int_\beta^x$ when $x > \beta$. Then:

1. For every $N_e > 0$ such that $z \mapsto W(z)^{2 N_e}$ is integrable on $\mathbb{R}$, the
   function $\psi(z) = W(z)^{2 N_e} / \int_{\mathbb{R}} W(y)^{2 N_e} \, dy$ is positive
   everywhere, twice continuously differentiable, has integral $1$ over $\mathbb{R}$, and
   satisfies $(F_{N_e} \psi)(z) = 0$ for every real $z$. Moreover, every nonnegative, twice
   continuously differentiable function $\varphi$ with integral $1$ over $\mathbb{R}$ and
   $(F_{N_e} \varphi)(z) = 0$ for every real $z$ equals $\psi$.
2. For every $N_e > 0$ and every real $\beta$ such that $w \mapsto W(w)^{2 N_e}$ is integrable
   on $(-\infty, \beta]$, the function $T = T_{N_e, \beta}$ satisfies $(L_{N_e} T)(x) = -1$ for
   every $x < \beta$, $T(\beta) = 0$, and $W(x)^{2 N_e} \, T'(x) \to 0$ as $x \to -\infty$.
   Moreover, every function $u : \mathbb{R} \to \mathbb{R}$ that is continuous on
   $(-\infty, \beta]$, such that for every $x < \beta$ both $u$ and $u'$ are differentiable at
   $x$ and $(L_{N_e} u)(x) = -1$, and such that $u(\beta) = 0$ and
   $W(x)^{2 N_e} \, u'(x) \to 0$ as $x \to -\infty$, satisfies $u(x) = T(x)$ for every
   $x \le \beta$.
3. Let $z_0 < z_1 < \beta$ be real numbers with $\ell''(z_0) < 0$ and $\ell''(z_1) > 0$; here
   $z_0$ plays the role of the adaptive peak and $z_1$ of the fitness valley. Assume that
   $W(w) \, W(z_1) < W(z_0) \, W(y)$ for all real numbers $w \le y$ with $z_0 \le y \le \beta$
   and $(w, y) \neq (z_0, z_1)$, that $W$ is integrable on $(-\infty, \beta]$, and that there
   are real numbers $R$ and $c < W(z_0)$ with $W(w) \le c$ for every $w \le R$. Then, as
   $N_e \to \infty$ through the real numbers,
   $$\frac{T_{N_e, \beta}(z_0)}{\dfrac{2 \pi}{G \sqrt{-\ell''(z_0) \, \ell''(z_1)}}
     \left( \dfrac{W(z_0)}{W(z_1)} \right)^{2 N_e}} \to 1.$$

Source: R. Lande, *Natural selection and random genetic drift in phenotypic evolution*,
Evolution 30 (1976), 314–334. With the heritable variance $h^2 \sigma^2$ held constant, one
generation of selection moves the mean phenotype by $h^2 \sigma^2$ times the derivative of the
logarithm of mean fitness (equation (7), p. 316). In a population of effective size $N$, the
diffusion approximation to the mean phenotype takes that change as its drift and
$h^2 \sigma^2 / N$ as its infinitesimal variance (equation (21) and the paragraph after it,
p. 324), and its equilibrium density is a constant multiple of mean fitness to the power $2 N$
(equation (22), p. 324): this is the stationary density of part 1, with $G = h^2 \sigma^2$ and
$N_e = N$. R. Lande, *Expected time for random genetic drift of a population between stable
phenotypic states*, Proc. Natl. Acad. Sci. USA 82 (1985), 7641–7645, gives the same density
normalized to integral $1$ (Eq. 2, p. 7642), the backward equation with the generator
$L_{N_e}$ above for the expected time to hit either of two absorbing points, with its solution
as a double integral (Eqs. 3a, 3b and 4, p. 7642), and in its abstract (p. 7641) the finding
that, starting close to a local fitness maximum, the mean waiting time before a peak shift grows
roughly exponentially with $N_e$. The uniqueness clauses of parts 1 and 2, the regularity and
integrability hypotheses, the one-sided passage time of part 2 with its condition as
$x \to -\infty$, and the exact asymptotic of part 3, with its rate $(W(z_0) / W(z_1))^{2 N_e}$,
its prefactor $2 \pi / (G \sqrt{-\ell''(z_0) \, \ell''(z_1)})$ and its hypotheses, are this
statement's own formulation. -/
theorem_wanted lande_peak_shift_diffusion (G : ℝ) (hG : 0 < G) (W : ℝ → ℝ)
    (hW : ∀ z, 0 < W z) (hWc : ContDiff ℝ 2 W) :
    let landeDrift : ℝ → ℝ := fun z => G * deriv (fun y => Real.log (W y)) z
    let landeFokkerPlanck : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun Ne φ z =>
      G / (2 * Ne) * deriv (deriv φ) z - deriv (fun y => landeDrift y * φ y) z
    let landeGenerator : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun Ne u z =>
      G / (2 * Ne) * deriv (deriv u) z + landeDrift z * deriv u z
    let landePassageTime : ℝ → ℝ → ℝ → ℝ := fun Ne β x =>
      2 * Ne / G * ∫ y in x..β, W y ^ (-(2 * Ne)) * ∫ w in Set.Iic y, W w ^ (2 * Ne)
    let logFitnessCurvature : ℝ → ℝ := fun z => deriv (deriv fun y => Real.log (W y)) z
    (∀ Ne : ℝ, 0 < Ne → Integrable (fun z => W z ^ (2 * Ne)) →
      let ψ : ℝ → ℝ := fun z => W z ^ (2 * Ne) / ∫ y, W y ^ (2 * Ne)
      (∀ z, 0 < ψ z) ∧ ContDiff ℝ 2 ψ ∧ (∫ z, ψ z) = 1 ∧
      (∀ z, landeFokkerPlanck Ne ψ z = 0) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → (∀ z, 0 ≤ φ z) → (∫ z, φ z) = 1 →
        (∀ z, landeFokkerPlanck Ne φ z = 0) → φ = ψ) ∧
    (∀ Ne β : ℝ, 0 < Ne → IntegrableOn (fun w => W w ^ (2 * Ne)) (Set.Iic β) →
      let T : ℝ → ℝ := landePassageTime Ne β
      (∀ x < β, landeGenerator Ne T x = -1) ∧ T β = 0 ∧
      Tendsto (fun x => W x ^ (2 * Ne) * deriv T x) atBot (𝓝 0) ∧
      ∀ u : ℝ → ℝ, ContinuousOn u (Set.Iic β) →
        (∀ x < β, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
          landeGenerator Ne u x = -1) →
        u β = 0 → Tendsto (fun x => W x ^ (2 * Ne) * deriv u x) atBot (𝓝 0) →
        ∀ x ≤ β, u x = T x) ∧
    ∀ z₀ z₁ β : ℝ, z₀ < z₁ → z₁ < β →
      logFitnessCurvature z₀ < 0 → 0 < logFitnessCurvature z₁ →
      (∀ w y : ℝ, w ≤ y → z₀ ≤ y → y ≤ β → (w, y) ≠ (z₀, z₁) →
        W w * W z₁ < W z₀ * W y) →
      IntegrableOn W (Set.Iic β) →
      (∃ R c : ℝ, c < W z₀ ∧ ∀ w ≤ R, W w ≤ c) →
      Tendsto (fun Ne : ℝ => landePassageTime Ne β z₀ /
          (2 * Real.pi /
              (G * Real.sqrt (-logFitnessCurvature z₀ * logFitnessCurvature z₁)) *
            (W z₀ / W z₁) ^ (2 * Ne)))
        atTop (𝓝 1)

end WantedExt.Biology.SelectionLimitsPhenotypicDriftWanted
