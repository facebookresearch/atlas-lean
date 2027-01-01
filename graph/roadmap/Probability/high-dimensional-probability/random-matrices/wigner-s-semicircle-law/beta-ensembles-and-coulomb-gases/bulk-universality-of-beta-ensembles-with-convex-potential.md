# Bulk gap universality for beta-ensembles with uniformly convex analytic potential

For every $\beta>0$, a uniformly convex analytic beta-ensemble and the Gaussian beta-ensemble have the same asymptotic bulk gap averages at energies with the same positive equilibrium density.

Let $\beta>0$ and let $V:\mathbb R\to\mathbb R$ be real analytic with $\inf_{x\in\mathbb R}V''(x)>0$. Write $\lambda_1\le\cdots\le\lambda_N$ for the ordered points of the [one-dimensional beta-ensemble](general-one-dimensional-beta-ensemble.md) $\mathbb P_{N,\beta,V}$, and $\lambda_1^{\mathrm G}\le\cdots\le\lambda_N^{\mathrm G}$ for the ordered points of the [Gaussian beta-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md). Write $\mathbb E_V$ and $\mathbb E_{\mathrm G}$ for their expectations. The [equilibrium measure](frostman-variational-characterization-equilibrium-measure.md) minimizing the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md) $I_V$ has density $\rho_V$ on a single interval $[A,B]$. The Gaussian equilibrium density is the [semicircle density](../semicircle-pdfreal.md) $\rho_{\mathrm{sc}}$ on $[-2,2]$.

Choose $E\in(A,B)$ and $E'\in(-2,2)$ with $\rho_V(E)=\rho_{\mathrm{sc}}(E')>0$. Fix $0<k\le 1/2$. For sufficiently large integers $N$, use the integer block size $K=\lfloor N^k\rfloor$ and the labels

$$
L=\left\lfloor N\int_A^E\rho_V(x)\,dx\right\rfloor,
\qquad L'=\left\lfloor N\int_{-2}^{E'}\rho_{\mathrm{sc}}(x)\,dx\right\rfloor.
$$

Put $I=\{L+1,\ldots,L+K\}$ and $I'=\{L'+1,\ldots,L'+K\}$, using only $N$ for which $1\le L$, $L+K+1\le N$, $1\le L'$, and $L'+K+1\le N$. For every smooth compactly supported $G:\mathbb R\to\mathbb R$,

$$
\lim_{N\to\infty}\left|\mathbb E_V\!\left[\frac1K\sum_{i\in I}G\bigl(N(\lambda_i-\lambda_{i+1})\bigr)\right]-\mathbb E_{\mathrm G}\!\left[\frac1K\sum_{i\in I'}G\bigl(N(\lambda_i^{\mathrm G}-\lambda_{i+1}^{\mathrm G})\bigr)\right]\right|=0.
$$

## Remarks

For the distinct energy-averaged marginal statement, see [Averaged bulk universality for one-cut regular analytic beta-ensembles](bulk-universality-of-beta-ensembles-with-non-convex-potential.md).

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [The Gaussian beta-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Semicircle density](../semicircle-pdfreal.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Optimal bulk rigidity for beta-ensembles with uniformly convex analytic potential](optimal-bulk-rigidity-for-convex-analytic-beta-ensembles.md)
- [Local relaxation comparison with a Gaussian reference](local-equilibrium-and-bulk-gap-universality-from-rigidity.md)

The removal of the quadratic confinement uses the local relaxation estimate, Proposition 4.2 of the source.

## Expansion

State the local relaxation estimate (4.16) for the conditional Gibbs law and its quadratically confined version, and link its use in the matched-density comparison.

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752); read in [arXiv:1104.2272v5](https://arxiv.org/abs/1104.2272v5), (2.1)–(2.2) and Theorem 2.1 for the ensemble, potential and bulk window, pp. 4–5; §4.1 for integer labels, p. 24; Proposition 4.2 for local relaxation and (4.41) and the two sentences following it for the matched-density conclusion, pp. 26–27 and 31.
