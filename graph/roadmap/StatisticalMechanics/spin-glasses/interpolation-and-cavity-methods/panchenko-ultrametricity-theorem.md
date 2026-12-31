# Panchenko's ultrametricity theorem for spin-glass overlaps

Any weakly exchangeable infinite positive-semidefinite overlap array $(R_{\ell,\ell'})$ satisfying the Ghirlanda–Guerra identities is almost surely ultrametric, $R_{1,2} \ge \min(R_{1,3}, R_{2,3})$, providing the structural foundation for the Parisi formula.

Let $R = (R_{\ell, \ell'})_{\ell, \ell' \ge 1}$ be a random infinite symmetric positive-semidefinite array taking values in $[-1, 1]$ with $R_{\ell, \ell} = 1$, invariant in distribution under all finite permutations of the replica indices (weakly exchangeable). Assume $R$ satisfies the Ghirlanda–Guerra identities for every $n \ge 2$, every bounded measurable $f(R^n)$, and every integer $p \ge 1$:

$$
\mathbb{E}\big[f(R^n)\, R_{1, n+1}^p\big] = \frac{1}{n}\, \mathbb{E}[f(R^n)]\, \mathbb{E}[R_{1,2}^p] + \frac{1}{n} \sum_{\ell=2}^{n} \mathbb{E}\big[f(R^n)\, R_{1, \ell}^p\big].
$$

**Theorem (Panchenko, 2013).** Almost surely, the overlap array $R$ satisfies the *ultrametric triangle inequality*:

$$
\mathbb{P}\Big(R_{1,2} \ge \min\big(R_{1,3},\, R_{2,3}\big)\Big) = 1.
$$

## Depends on

- [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md): Ghirlanda–Guerra overlap identities
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md): conditional replica-overlap law and invariance under random exponential reweighting
- [Existence of regular conditional distributions](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md): the law of $R_{1,n+1}$ given $R^n$
- [Uniqueness of the conditional expectation](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md): identification of each conditional moment
- [Compactly supported measures are determined by their moments](../../../Analysis/harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md): uniqueness of the overlap law on $[-1,1]$ given its moments
- [Invariance under overlap reweighting](overlap-reweighting-invariance.md): the invariance principle used in the proof of random-measure ultrametricity
- [Ultrametricity for random measures satisfying the Ghirlanda–Guerra identities](random-measure-ultrametricity.md)
- [Dovbysh–Sudakov representation of weakly exchangeable overlap arrays](../spherical-parisi-and-cavity-bridge/dovbysh-sudakov-overlap-representation.md)
- [The support of a measure on a hereditarily Lindelöf space is conull](../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/support-of-a-measure-is-conull.md): upper bound for the norms of the replicas
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): lower bound for these norms

## Background

- [The Parisi formula for the SK model](../sherrington-kirkpatrick-model/tendsto-free-energy-parisi.md): Parisi formula for the Sherrington–Kirkpatrick model
- [Ruelle probability cascades](../spherical-parisi-and-cavity-bridge/ruelle-probability-cascades.md): random ultrametric overlap arrays
- [Aizenman–Sims–Starr extended variational cavity principle](../spherical-parisi-and-cavity-bridge/aizenman-sims-starr-extended-variational-principle.md): a lower bound for the free energy by overlap structures

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Theorem 1, [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- D. Panchenko, "The Parisi formula for mixed $p$-spin models", *Annals of Probability* 42 (2014), 946–966, [doi:10.1214/12-AOP800](https://doi.org/10.1214/12-AOP800).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Chapter 2, Theorem 2.14, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
- arXiv:1112.1003v2 (2015), read; published as *Annals of Mathematics* 177 (2013), 383–393.
- D. Panchenko, ["The Parisi ultrametricity conjecture"](https://doi.org/10.4007/annals.2013.177.1.8), *Annals of Mathematics* 177 (2013), p. 383, (1.1)–(1.2) (bounded measurable tests and the conditional mixture for random measures), and pp. 385–386, Theorem 2, (2.4) (overlap reweighting).
