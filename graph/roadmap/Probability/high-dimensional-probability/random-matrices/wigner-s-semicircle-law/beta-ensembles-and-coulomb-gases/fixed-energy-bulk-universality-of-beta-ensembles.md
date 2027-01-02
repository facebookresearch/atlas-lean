# Fixed-energy bulk universality for beta-ensembles with β ≥ 1

For $\beta\ge1$, the fixed-energy correlation functions of a regular one-cut beta-ensemble and of the Gaussian beta-ensemble agree in the limit, with a polynomial error, at bulk energies with the same positive equilibrium density. There is no averaging over the energy.

Let $\beta\ge1$ and let $V:\mathbb R\to\mathbb R$ be $C^4$, with $V''$ bounded below and $V(x)>(2+\alpha)\log(1+|x|)$ for some $\alpha>0$ and all sufficiently large $|x|$. Assume the [equilibrium measure](frostman-variational-characterization-equilibrium-measure.md) minimizing the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md) $I_V$ has density $\rho_V$ supported on a single interval $[A,B]$, and that $V$ is regular in the sense of Kuijlaars and McLaughlin as assumed in §2.3.4 of the source. In particular, $\rho_V$ is positive in the interior and vanishes like a square root at both endpoints. Write $p_V^{(k)}$ for the $k$-point [correlation functions](beta-ensemble-correlation-functions.md) of the [one-dimensional beta-ensemble](general-one-dimensional-beta-ensemble.md), and $p_\beta^{(k)}$ for those of the [Gaussian beta-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md) with potential $x^2/2$ and equilibrium [semicircle density](../semicircle-pdfreal.md) $\rho_{\mathrm{sc}}$.

Choose $E\in(A,B)$ and $E'\in(-2,2)$ so that $r=\rho_V(E)=\rho_{\mathrm{sc}}(E')>0$. For an integer $k\ge1$ and a smooth compactly supported $O:\mathbb R^k\to\mathbb R$, there exist $C,\kappa>0$ independent of $N$ such that, for all sufficiently large $N$,

$$
\left|\int_{\mathbb R^k}O(\boldsymbol\alpha)\left[
 p_V^{(k)}\left(E+\frac{\alpha_1}{Nr},\ldots,E+\frac{\alpha_k}{Nr}\right)
 -p_\beta^{(k)}\left(E'+\frac{\alpha_1}{Nr},\ldots,E'+\frac{\alpha_k}{Nr}\right)
\right]d\boldsymbol\alpha\right|\le C N^{-\kappa},
\qquad d\boldsymbol\alpha=d\alpha_1\cdots d\alpha_k.
$$

This is the matched-density case of the comparison; it does not equate two unnormalized correlation functions at different bulk densities.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Correlation functions of a one-dimensional beta-ensemble](beta-ensemble-correlation-functions.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)
- [The Gaussian beta-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Semicircle density](../semicircle-pdfreal.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

The coupling of the two stationary Dyson Brownian motions, rigidity and level repulsion along their flows, and the homogenization estimate for their difference.

## Expansion

Link the coupled stationary flows (8.1)–(8.3), the rigidity and level-repulsion input (8.10)–(8.11) and Lemma 8.1, the short-range approximation (8.6)–(8.9) and Lemma 8.2, the finite-speed estimate of Lemma 8.3, and the homogenization of §8.1.4 used for the localized observables in §8.2. Keep the matched local densities and the compact test support in the statement.

## Sources

- B. Landon, P. Sosoe and H.-T. Yau, *Fixed energy universality of Dyson Brownian motion*, Adv. Math. 346 (2019), 1137–1332, [DOI](https://doi.org/10.1016/j.aim.2019.02.010); read in [arXiv:1609.09011v3](https://arxiv.org/abs/1609.09011v3), the version incorporating referee comments. The model, regularity hypothesis and fixed-energy estimate are in §2.3.4, (2.17)–(2.19), pp. 10–11; the matched-density coordinates are (8.1)–(8.3), p. 101; the proof with localized tests is in §8.2, (8.113)–(8.119), pp. 113–114. The page uses only the case with a common density in both terms.
