# Fixed-energy bulk universality for beta-ensembles with β ≥ 1

For $\beta \ge 1$ and a $C^4$ one-cut regular potential with second derivative bounded below, the rescaled $k$-point correlation functions of a one-dimensional $\beta$-ensemble at a fixed bulk energy, without energy averaging, agree with those of the Gaussian $\beta$-ensemble at any bulk energy up to an error $O(N^{-\kappa})$.

Let $\beta \ge 1$ and let $V : \mathbb{R} \to \mathbb{R}$ be a $C^4$ function with second derivative bounded below such that, for some $\alpha > 0$,

$$
V(x) > (2 + \alpha)\log(1 + |x|) \quad \text{for all large } x.
$$

Assume that the [equilibrium measure](frostman-variational-characterization-equilibrium-measure.md) $\mu_V$ of $V$, the minimizer of the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md) $I_V$, has a density $\rho_V$ supported on a single interval $[A, B]$, and that $V$ is regular in the sense of Kuijlaars and McLaughlin: Bourgade, Erdős and Yau (2012), equation (1.4), recall this as $\rho_V$ being positive on $(A, B)$ and vanishing like a square root at $A$ and at $B$, $\rho_V(t) = s_A\sqrt{t - A}(1 + O(t - A))$ as $t \to A^+$ and $\rho_V(t) = s_B\sqrt{B - t}(1 + O(B - t))$ as $t \to B^-$ for some $s_A, s_B > 0$. Let $p_V^{(k)}$ be the $k$-point [correlation functions](beta-ensemble-correlation-functions.md) of the [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) $\mathbb{P}_{N,\beta,V}$, and $p_\beta^{(k)}$ those of the [Gaussian $\beta$-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md), the case $V(x) = x^2/2$, whose equilibrium density is the [semicircle density](../semicircle-pdfreal.md) $\rho_{\mathrm{sc}}$.

Let $E \in (A, B)$, $E' \in (-2, 2)$, $k \ge 1$, and let $O$ be a smooth test function on $\mathbb{R}^k$. Then there is a $\kappa > 0$ such that

$$
\left| \frac{1}{\rho_V(E)^k} \int O(\alpha_1, \dots, \alpha_k)\, p_V^{(k)}\Bigl(E + \frac{\alpha_1}{N\rho_V(E)}, \dots, E + \frac{\alpha_k}{N\rho_V(E)}\Bigr) d\alpha_1 \cdots d\alpha_k - \frac{1}{\rho_{\mathrm{sc}}(E')^k} \int O(\alpha_1, \dots, \alpha_k)\, p_\beta^{(k)}\Bigl(E' + \frac{\alpha_1}{N\rho_{\mathrm{sc}}(E')}, \dots, E' + \frac{\alpha_k}{N\rho_{\mathrm{sc}}(E')}\Bigr) d\alpha_1 \cdots d\alpha_k \right| \le C N^{-\kappa},
$$

with a constant $C$ independent of $N$.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Correlation functions of a one-dimensional beta-ensemble](beta-ensemble-correlation-functions.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [The Gaussian β-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

None.

## Expansion

The source proves this in its §8 by coupling Dyson Brownian motion flows. A good expansion links pages for:

1. **The coupled flows** (§8.1, equations (8.1)–(8.3)): the $\beta$-Dyson Brownian motion with drift $-V'/2$, which leaves the $\beta$-ensemble with potential $V$ invariant, driven by the same Brownian motions as the one that leaves the Gaussian $\beta$-ensemble invariant, after rescaling so that $\int_{-\infty}^0 \rho_V = \frac12$ and $\rho_V(0) = \rho_{\mathrm{sc}}(0)$.
2. **Rigidity and level repulsion** along the flows (the event (8.10)–(8.11) and Lemma 8.1): the source takes the rigidity estimates from Bourgade–Erdős–Yau (2014) with its Appendix B, and level repulsion from Erdős–Yau, *Gap universality of generalized Wigner and $\beta$-ensembles* (J. Eur. Math. Soc. 17 (2015)).
3. **Short-range approximation, finite speed of propagation and homogenization** for the difference of the two flows: the short-range process (8.6)–(8.9) and Lemma 8.2, finite speed estimates (§8.1.1, Lemma 8.3), the parabolic equation (§8.1.2), cut-offs of the initial data (§8.1.3) and homogenization (§8.1.4), which give the theorem in §8.2.

## Sources

- B. Landon, P. Sosoe and H.-T. Yau, *Fixed energy universality of Dyson Brownian motion*, Adv. Math. 346 (2019), 1137–1332, [DOI](https://doi.org/10.1016/j.aim.2019.02.010); read in [arXiv:1609.09011v4](https://arxiv.org/abs/1609.09011v4): §2.3.4, equations (2.17)–(2.18), Theorem 2.4 and estimate (2.19), pp. 10–11; §8, pp. 101–114.
- P. Bourgade, L. Erdős and H.-T. Yau, *Bulk universality of general $\beta$-ensembles with non-convex potential*, J. Math. Phys. 53 (2012), no. 9, 095221, [DOI](https://doi.org/10.1063/1.4751478); read in [arXiv:1201.2283v2](https://arxiv.org/abs/1201.2283v2), equation (1.4), p. 3, for the notion of a regular potential.
