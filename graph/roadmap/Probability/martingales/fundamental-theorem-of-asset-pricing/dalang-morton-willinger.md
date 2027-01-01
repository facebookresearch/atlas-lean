# Dalang–Morton–Willinger theorem

Let $(\Omega, \mathcal F, (\mathcal F_t)_{t=0}^T, \mathbb P)$ be a filtered probability space with finite horizon $T \in \mathbb N$ and let $S = (S_t)_{t=0}^T$ be an adapted process in $\mathbb R^d$ of discounted asset prices. A self-financing strategy is a predictable process $H = (H_t)_{t=1}^T$ in $\mathbb R^d$, with gains $G_T(H) = \sum_{t=1}^T H_t \cdot (S_t - S_{t-1})$; an arbitrage is an $H$ with $G_T(H) \ge 0$ almost surely and $\mathbb P(G_T(H) > 0) > 0$. Then there is no arbitrage if and only if there is a probability measure $Q \sim \mathbb P$ with bounded density $dQ/d\mathbb P$ under which $S$ is a martingale.

No finiteness of $\Omega$ and no integrability of the prices under $\mathbb P$ are assumed.

## Expansion

A good expansion first checks the statement, with the bounded density and without any integrability assumption, against the sources cited below, and completes their locators. The deduction from the pages listed under Proof depends on is complete once the [conditional one-period theorem](conditional-one-period-ftap.md) is broken down.

## Depends on

None.

## Proof depends on

- [Conditional one-period fundamental theorem of asset pricing](conditional-one-period-ftap.md)
- [Multi-period no arbitrage implies conditional one-period no arbitrage](no-arbitrage-implies-one-period-no-arbitrage.md)
- [Conditional one-period no arbitrage implies multi-period no arbitrage](one-period-no-arbitrage-implies-no-arbitrage.md)
- [An equivalent measure with bounded density under which the prices are integrable](equivalent-measure-with-integrable-prices.md)
- [A one-period change of measure keeps the later martingale increments](one-period-change-of-measure-keeps-later-increments.md)
- [Conditional Bayes formula under an absolutely continuous change of measure](../../foundations/conditional-expectation-and-conditioning/cond-exp-bayes-density.md), which turns the conditional mean 0 of an increment under the measure of the conditional one-period theorem into the hypothesis of the page on the change of measure.

## Sources

The theorem is due to Dalang, Morton and Willinger. Its deduction from the pages listed above is derived here, with the proof in the commit message.

- R. C. Dalang, A. Morton and W. Willinger, "Equivalent martingale measures and no-arbitrage in stochastic securities market models", *Stochastics and Stochastic Reports* 29(2):185–201, 1990 (not read; unverified).
- H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, de Gruyter, Section 5.2 (not read; unverified).
- Yu. M. Kabanov and C. Stricker, "A teachers' note on no-arbitrage criteria", in *Séminaire de Probabilités XXXV*, Lecture Notes in Mathematics 1755, Springer, 2001, pp. 149–152, Theorem 1 (not read; unverified).
