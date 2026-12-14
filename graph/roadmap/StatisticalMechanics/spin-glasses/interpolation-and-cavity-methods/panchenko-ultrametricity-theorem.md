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

Moreover, together with Dovbysh–Sudakov representation, ultrametricity forces the Gibbs overlap distribution to coincide with a Ruelle probability cascade (hierarchical tree of pure states), which in turn yields the matching Aizenman–Sims–Starr cavity lower bound completing the proof of the Parisi formula for general mixed $p$-spin models.

## Depends on

- [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md): Ghirlanda–Guerra overlap identities

## Proof depends on

- [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md): conditional replica-overlap law and invariance under random exponential reweighting
- [Ultrametricity for random measures satisfying the Ghirlanda–Guerra identities](random-measure-ultrametricity.md): the theorem for the random measure that represents the array.
- [Dovbysh–Sudakov representation of weakly exchangeable overlap arrays](../spherical-parisi-and-cavity-bridge/dovbysh-sudakov-overlap-representation.md): the array as the overlap array of replicas sampled from a random measure.
- The passage from the power test functions $R_{1,n+1}^p$ in the identities above to bounded measurable test functions, by approximation on $[-1,1]$.

## Background

- [The Parisi formula for the SK model](../sherrington-kirkpatrick-model/tendsto-free-energy-parisi.md): Parisi formula for the Sherrington–Kirkpatrick model

## Expansion

Prerequisites still to attach: the reduction of this array form to the [random-measure form](random-measure-ultrametricity.md), through the [Dovbysh–Sudakov representation](../spherical-parisi-and-cavity-bridge/dovbysh-sudakov-overlap-representation.md) of the array, whose measure's marginal on the Hilbert-space factor is supported in the unit ball because the array has unit diagonal, and the passage from the power test functions $R_{1,n+1}^p$ to bounded measurable test functions by approximation on $[-1,1]$; and the open dependency of the random-measure form, the [sphere support](overlap-sphere-support.md) cited from Theorem 2 of D. Panchenko, "A connection between Ghirlanda–Guerra identities and ultrametricity", *Annals of Probability* 38 (2010), 327–347.

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Section 1, Theorem 1, and Section 3, proof of Theorem 1, [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Section 1, Theorem 1, and Section 3, proof of Theorem 1.
- D. Panchenko, "The Parisi formula for mixed $p$-spin models", *Annals of Probability* 42 (2014), 946–966, [doi:10.1214/12-AOP800](https://doi.org/10.1214/12-AOP800).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Chapter 2, Theorem 2.14, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
