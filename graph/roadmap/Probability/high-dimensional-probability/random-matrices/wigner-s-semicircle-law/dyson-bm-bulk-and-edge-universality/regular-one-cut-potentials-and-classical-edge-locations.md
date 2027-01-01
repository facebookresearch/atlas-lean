# Regular one-cut potentials, classical locations and the left-edge normalization

A $C^4$ potential $V$ with $\inf V'' > -\infty$ and logarithmic growth is regular and one-cut when its equilibrium density is positive on one interval and vanishes like a square root at both endpoints, and the Frostman inequality is strict off that interval; its classical locations are the quantiles of that density, and it is normalized at the left edge when the edge is $0$ and the square-root coefficient is $1$.

Let $V \in C^4(\mathbb{R})$ be a real function such that

- (**convexity bound**) $\inf_{x \in \mathbb{R}} V''(x) \ge -2W$ for some constant $W \ge 0$, and
- (**growth**) $V(x) > (2 + \alpha) \ln(1 + |x|)$ for some $\alpha > 0$ and all sufficiently large $|x|$.

Let $\mu_V$ be the equilibrium measure of $V$, the minimizer of the weighted logarithmic energy $I_V$ over probability measures on $\mathbb{R}$.

1. **Regular one-cut potential.** $V$ is *regular and one-cut* when $\mu_V$ has a continuous density $\rho_V$, the equilibrium density, which is supported on a single interval $[A, B]$ with $A < B$, is positive on $(A, B)$, and vanishes like a square root at each endpoint: for some constants $s_A, s_B > 0$,

    $$
    \rho_V(t) = s_A \sqrt{t - A}\,\bigl(1 + O(t - A)\bigr), \quad t \to A^+, \qquad \rho_V(t) = s_B \sqrt{B - t}\,\bigl(1 + O(B - t)\bigr), \quad t \to B^-,
    $$

    and when the Frostman inequality is strict off the support, as for the [one-cut regular equilibrium density](../beta-ensembles-and-coulomb-gases/one-cut-regular-equilibrium-density-formula.md): with $U_{\mu_V}(x) = -\int \log|x - y|\, d\mu_V(y)$ and $c_V$ the constant value of $U_{\mu_V} + \frac{1}{2} V$ on $[A, B]$,

    $$
    U_{\mu_V}(x) + \frac{1}{2} V(x) > c_V \qquad \text{for all } x \in \mathbb{R} \setminus [A, B].
    $$

2. **Classical locations.** For $N \ge 1$ and $k \in \llbracket 1, N \rrbracket$ the classical location $\gamma_k = \gamma_k(N)$ is the smallest real number with

    $$
    \int_{-\infty}^{\gamma_k} \rho_V(s)\, ds = \frac{k}{N},
    $$

    and $\hat{k} := \min\{k, N + 1 - k\}$. Here $\llbracket p, q \rrbracket := [p, q] \cap \mathbb{Z}$.

3. **Left-edge normalization.** A regular one-cut potential $V$ is *normalized at the left edge* when $A = 0$ and $s_A = 1$, that is,

    $$
    \rho_V(t) = \sqrt{t}\,\bigl(1 + O(t)\bigr), \qquad t \to 0^+.
    $$

## Depends on

- [Weighted logarithmic energy](../beta-ensembles-and-coulomb-gases/weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](../beta-ensembles-and-coulomb-gases/frostman-variational-characterization-equilibrium-measure.md)

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 2.1, equations (2.3)–(2.6) and (2.8) (theorem numbers here and on the neighbouring pages are those of arXiv:1306.5728v2).
