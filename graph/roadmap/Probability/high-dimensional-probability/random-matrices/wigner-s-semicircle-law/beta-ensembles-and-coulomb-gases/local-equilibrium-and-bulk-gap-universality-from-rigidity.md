# Local relaxation comparison with a Gaussian reference

The mean local gap observable of the quadratically confined conditional Gibbs law of a uniformly convex analytic beta-ensemble is asymptotically that of a Gaussian reference local relaxation law at the matched scale.

Let $\beta>0$ and let $V:\mathbb R\to\mathbb R$ be real analytic with $\inf V''>0$. Let $\mu$ be the ordered [one-dimensional beta-ensemble](general-one-dimensional-beta-ensemble.md) with potential $V$ and equilibrium density $\rho_V$ on $[A,B]$, obtained from the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md). The classical locations $\gamma_j$ are the quantiles of $\rho_V$ at $j/N$, using the least point of $[A,B]$ with cumulative mass at least $j/N$. Use a fixed bulk quantile $q\in[\kappa,1-\kappa]$ with $0<\kappa<1/2$. Fix $0<\phi\le 1/38$ and put $k=39\phi/2$. For sufficiently large integers $N$, put $L=\lfloor Nq\rfloor$, $K=\lfloor N^k\rfloor$, $\delta=N^{-(1-\phi)}$, $\widehat\tau=N^{-(1-3\phi)}$, and $I=\{L+1,\dots,L+K\}$. Use $N$ for which $1\le L$, $K\le(N-L)/2$, and $L+K+1\le N$.

Write $y=(\lambda_j)_{j\notin I}$ for the outside points of a draw from $\mu$ and $x=(\lambda_j)_{j\in I}$ for its inside points. Let $u(y,x)$ denote the density of the ordered law evaluated at the $N$ coordinates with $x$ and $y$ placed at their original labels, set to zero off the strictly ordered region. For each strictly increasing $y$, the local relaxation law $\mu_y^{\widehat\tau}$ has density

$$
\frac{u(y,x)\exp\!\left(-\frac{N}{2\widehat\tau}\sum_{j\in I}(x_j-\gamma_j)^2\right)}{\displaystyle\int^-_{\mathbb R^K}u(y,w)\exp\!\left(-\frac{N}{2\widehat\tau}\sum_{j\in I}(w_j-\gamma_j)^2\right)\,dw}.
$$

Here $\int^-$ denotes the lower Lebesgue integral. The inside points are ordered between $y_L$ and $y_{L+K+1}$. This is the normalized density version of conditioning the quadratically weighted law on $y$, as in (4.2)–(4.3).

For the reference, take a central block of $K$ internal points of the [Gaussian beta-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md), with $L'=\lfloor(N-K-1)/2\rfloor$, $1\le L'$, and $L'+K+1\le N$. Use the reference coordinates of §§4.2–4.3: translate the two classical boundary intervals to center them and scale the Gaussian law so that its classical reference interval $[\theta_{L'},\theta_{L'+K+1}]$ has the same length as $[\gamma_L,\gamma_{L+K+1}]$. Here $\theta_j$ are the Gaussian classical locations in those reference coordinates. Write $I'=\{L'+1,\dots,L'+K\}$. Define $\sigma_\theta^{\widehat\tau}$ by the same normalized density formula with the reference Gaussian density in these coordinates, block $I'$, outside configuration fixed to $(\theta_j)_{j\notin I'}$, and the quadratic weight centered at $(\theta_j)_{j\in I'}$, as in (4.31)–(4.32). Denote its inside points by $z$.

For every smooth compactly supported $G:\mathbb R\to\mathbb R$, the local comparison of Theorem 4.4 is

$$
\lim_{N\to\infty}\left(\mathbb E_{y\sim\mu}\mathbb E_{\mu_y^{\widehat\tau}}\!\left[\frac1K\sum_{i=L+1}^{L+K-1}G\bigl(N(x_i-x_{i+1})\bigr)\right]-\mathbb E_{\sigma_\theta^{\widehat\tau}}\!\left[\frac1K\sum_{i=L'+1}^{L'+K-1}G\bigl(N(z_i-z_{i+1})\bigr)\right]\right)=0.
$$

The outer expectation is over the marginal law of the original external points, not the relaxed law. The last summand of each block is set to zero, so only gaps between two internal points enter each sum. The reference block may be relabeled by $I$, as in the source. This is a comparison of local relaxed laws, not a conclusion about global gap universality for arbitrary rigid point processes.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [The Gaussian beta-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Semicircle density](../semicircle-pdfreal.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Conditional distribution from a joint density](../../../../distributions/distribution-functions/probability-density-functions/cond-distrib-ae-eq-with-density-cond-den.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Optimal bulk rigidity for beta-ensembles with uniformly convex analytic potential](optimal-bulk-rigidity-for-convex-analytic-beta-ensembles.md)

## Expansion

State the conditional and relaxed laws of (4.1)–(4.6), the good-boundary event (4.7) and its estimate in Lemma 4.1, the local relaxation estimate in Proposition 4.2, the reference law in (4.31)–(4.34), and the reference comparison of Proposition 4.5. Keep the required scale conditions (4.15) and (4.20), and distinguish the fixed reference interval from the random interval given the external points.

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752); read in [arXiv:1104.2272v5](https://arxiv.org/abs/1104.2272v5), §2 (2.1)–(2.2), p. 4, and §§4.1–4.3, pp. 24–31. The local and relaxation laws are (4.2)–(4.6); the location matching is (4.20)–(4.24); the reference law and relabeling are (4.31)–(4.34) and their intervening text; the test-function limit is Theorem 4.4, (4.37), with the zero-last-summand convention given after (4.15). Proposition 4.5 and §5 give the remaining reference comparison.
