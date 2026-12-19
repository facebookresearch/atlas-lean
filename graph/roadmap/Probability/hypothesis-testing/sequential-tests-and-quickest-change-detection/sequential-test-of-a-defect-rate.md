# Sequential test of a defect rate

Let $\alpha,q\in(0,1)$. On $\Omega=\mathbb{N}^{\mathbb{N}}$ with its product sigma-algebra, let $P_\theta$ be the product of
Bernoulli count laws with parameter $\theta\in(0,1)$, and let $X_i$ be coordinate $i$. These coordinates are independent,
strongly measurable and binary almost surely under each $P_\theta$, not on every path in $\Omega$. Use their natural filtration.
Define the total likelihood-ratio factor by

$$L_\theta(k)=\begin{cases}q/\theta&k=1,\\(1-q)/(1-\theta)&k=0,\\0&k\notin\{0,1\},\end{cases}
\qquad E_n^\theta=\prod_{i=0}^n L_\theta(X_i),\quad n\ge0.$$

On almost every path this is the usual product of binary Bernoulli likelihood ratios. In particular $E_0^\theta$ is one
likelihood ratio, not pointwise one. Under $P_\theta$ the process is a nonnegative martingale and $E_{P_\theta}E_n^\theta=1$:
each new independent factor has mean $\theta(q/\theta)+(1-\theta)((1-q)/(1-\theta))=1$.
Ville's inequality gives

$$P_\theta(\exists n:\ E_n^\theta\ge1/\alpha)\le\alpha.$$

Thus $\tau_\theta=\inf\{n:E_n^\theta\ge1/\alpha\}$, with value $\infty$ if the set is empty, has false-alarm probability at most
$\alpha$. This is a family of tests indexed by the specified null parameter, not one test uniform over an unknown defect rate.
For a production application, independent defects with a constant rate and a classification rule fixed in advance are modelling
assumptions, not conclusions about observed production data.

## Depends on

- [Product σ-algebra of a family of measurable spaces](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Strongly measurable function](../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/strongly-measurable.md)
- [Natural filtration of a family of functions](../../stochastic-processes/filtrations/filtration-natural.md)
- [Bernoulli likelihood-ratio process](anytime-valid-confidence-sequences/bernoulli-null-lr.md)
- [Martingales, submartingales and supermartingales](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Bernoulli random variable](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md)
- [Bernoulli likelihood-ratio e-process](anytime-valid-confidence-sequences/bernoulli-null-lr-e-process.md)
- [Ville's maximal inequality](anytime-valid-confidence-sequences/ville/ville-maximal-ineq.md)
- [Likelihood-ratio change of measure on the first $n$ observations](infinite-pi-apply-eq-set-lintegral-prod.md)
- [Radon–Nikodym derivative at an atom](../../distributions/discrete/radon-nikodym-derivatives-of-probability-mass-fu/rn-deriv-eq-measure-singleton-div.md)
- [Sequential rejection from a test martingale](anytime-valid-confidence-sequences/sequential-rejection-from-test-martingale.md)

## Expansion

A good expansion gives pages to the following prerequisites, which have none, and a settled source for the bound in
the form above.

- The product $\bigotimes_{i \in \mathbb{N}} \mu_i$ of a sequence of probability measures and the laws of its
  coordinates: Mathlib's `MeasureTheory.Measure.infinitePi` and `MeasureTheory.Measure.infinitePi_map_eval`.
- Strong measurability of a measurable map into $\mathbb{N}$: Mathlib's `Measurable.stronglyMeasurable`.
- The martingale property of the Radon–Nikodym derivatives of the restrictions of a finite measure to the σ-fields of a
  filtration, with respect to the restrictions of a probability measure (R. Durrett, *Probability: Theory and
  Examples*, 5th ed., Section 4.3.3, Lemma 4.3.6).
  [Decomposition and dichotomy for martingale densities](../../branching-processes/galton-watson-process/dichotomy-lemma-for-a-nonnegative-martingale-den.md)
  states it within a node still to expand.
- A source that states the bound for this likelihood ratio. Leads: Ramdas, Grünwald, Vovk and Shafer, Section 2.5,
  (8); Robbins, Section 1, (1);
  [Anytime-valid confidence sequence for a Bernoulli parameter](anytime-valid-confidence-sequences/bernoulli-anytime-coverage.md).

Ramdas, Grünwald, Vovk and Shafer give the likelihood-ratio martingale construction in Section 2.2, equations (3)–(4), p. 580, and the threshold rule in Section 2.6, p. 581, following equation (11), using Ville's inequality in Section 2.5, equation (8), p. 581.

The [test-martingale threshold rule](anytime-valid-confidence-sequences/sequential-rejection-from-test-martingale.md) supplies the sequential rejection step: reject the specified null as soon as the likelihood ratio reaches or exceeds $1/\alpha$. The first three prerequisites listed above still need dedicated pages.

## Background

- [Wald's sequential probability ratio test](sprt-time.md): the test with two boundaries.
- [Wald's inequality on the acceptance of the alternative](sprt-accept-one-ge.md): the bound at its upper boundary,
  with Wald's approximations.
- [Wald's equation](../../martingales/wald-s-equations/wald-s-equation/wald-equation.md): Wald's identity for stopped
  sums.

## Sources

- A. Ramdas, P. Grünwald, V. Vovk and G. Shafer, Game-theoretic statistics and safe anytime-valid inference, *Statistical Science* 38 (2023) 576–601, <https://doi.org/10.1214/23-STS894>: Section 2.2, equations (3)–(4), p. 580; Section 2.5, Ville's inequality, equation (8), p. 581; Section 2.6, the sequential test that rejects the first time a test martingale reaches $1/\alpha$, p. 581; preprint <https://arxiv.org/abs/2210.01948>.
- H. Robbins, Statistical methods related to the law of the iterated logarithm, *Annals of Mathematical Statistics* 41 (1970) 1397–1409, <https://doi.org/10.1214/aoms/1177696786>, Section 1, inequality (1) and its proof (2), p. 1397.
