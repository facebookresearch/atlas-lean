# Equilibrium measure for logarithmic and Riesz gases

Let $g$ be the interaction kernel and let the confining potential $V:\mathbb R^d\to(-\infty,\infty]$ satisfy (H1) and (H2) of Leblé–Serfaty. The regimes are $g(x)=-\log|x|$ for $d\in\{1,2\}$, or $g(x)=|x|^{-s}$ for $d\ge1$ and $0<s<d$ with $s\ge d-2$. For a Borel probability measure $\mu$ on $\mathbb R^d$, use the combined-integrand convention for the weighted mean-field energy:

$$
\mathcal I_V(\mu)=\iint_{\mathbb R^d\times\mathbb R^d}\left(g(x-y)+\frac{V(x)+V(y)}{2}\right)d\mu(x)\,d\mu(y).
$$

The integrand is bounded below under (H1) and (H2), so the energy lies in $(-\infty,\infty]$. In the logarithmic cases use the [weighted logarithmic energy convention](../weighted-logarithmic-energy-and-equilibrium-measure.md); in particular the combined integral avoids subtracting infinities. When $\int V\,d\mu<\infty$ the expression equals the sum of the separate interaction and potential integrals in (1.3).

An equilibrium measure is a Borel probability measure attaining the infimum of $\mathcal I_V$ over all Borel probabilities on $\mathbb R^d$. The notation $\mu_V$ in the asymptotic formulas refers to the unique minimizer furnished under (H1) and (H2) of the source. Its support is denoted by $\Sigma$.

## Depends on

- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](../d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md), for the interaction kernels.

## Sources

- T. Leblé and S. Serfaty, [*Large deviation principle for empirical fields of log and Riesz gases*](https://doi.org/10.1007/s00222-017-0738-0), *Invent. Math.* 210 (2017), 645–757; [authors' copy](https://math.nyu.edu/~serfaty/LDPcorrection.pdf), (1.3), p. 2, and §2.1, pp. 10–11.
