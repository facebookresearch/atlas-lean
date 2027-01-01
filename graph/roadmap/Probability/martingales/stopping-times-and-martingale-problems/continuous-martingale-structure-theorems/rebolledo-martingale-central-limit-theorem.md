# Rebolledo's martingale functional central limit theorem

Locally square-integrable martingales that start at zero, whose predictable brackets converge to a continuous deterministic limit, and whose compensated large-jump parts have brackets tending to zero, converge in law to a continuous Gaussian martingale.

**Theorem (Rebolledo's martingale central limit theorem).** For each $n$ let $M^n=(M^{n,1},\dots,M^{n,d})$ be a locally square-integrable cadlag martingale with $M^n_0=0$ on a filtered probability space, with predictable quadratic covariation $\langle M^{n,i},M^{n,j}\rangle$. Let $C:[0,\infty)\to\mathbb R^{d\times d}$ be continuous with $C(0)=0$ and $C(t)-C(s)$ symmetric nonnegative definite for $s\le t$. Suppose that for every $t\ge0$ and $\varepsilon>0$,

$$\langle M^{n,i},M^{n,j}\rangle_t\xrightarrow{\ \Pr\ }C_{ij}(t)\quad(1\le i,j\le d),\qquad \langle M^{n,\varepsilon}\rangle_t\xrightarrow{\ \Pr\ }0,$$

where $M^{n,\varepsilon}$ is the martingale part of $M^n$ formed by its jumps of norm greater than $\varepsilon$ compensated by their predictable compensator. Then $M^n$ converges in distribution in $D([0,\infty);\mathbb R^d)$ to the continuous centered Gaussian martingale with independent increments and covariance $C(t)$.

## Expansion

Split each martingale into its compensated large-jump part and a part with small jumps, and use the Lindeberg-type condition to discard the former by Lenglart's inequality. Show tightness of the small-jump parts through Aldous's criterion, controlled by the predictable brackets. Identify every limit point as a continuous martingale with deterministic bracket C, which by Levy's characterization in its time-changed form is the stated Gaussian martingale.

## Depends on

- [Predictable quadratic variation](../../doob-s-maximal-inequalities/predictable-quadratic-variation.md)
- [Skorokhod space](../../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)

## Proof depends on

- [Doob's L² maximal inequality in terms of the predictable quadratic variation, finite horizon](../../doob-s-maximal-inequalities/doob-sq-maximal-ineq-predictable-quadrat.md)
- [Aldous's tightness criterion](../../../central-limit-theorems/aldous-s-tightness-criterion-and-the-functional/is-tight-measure-set-array-polygon-of-al.md)
- [Doob-Meyer decomposition theorem](doob-meyer-decomposition.md)

## Sources

- R. Rebolledo, Central limit theorems for local martingales, Zeitschrift fur Wahrscheinlichkeitstheorie und verwandte Gebiete 51 (1980), 269-286, <https://doi.org/10.1007/BF00587353>.
