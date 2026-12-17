# Coifman–Lafon anisotropic diffusion kernel and Markov operator

The Coifman–Lafon family renormalizes an isotropic radial kernel $k_\varepsilon(x, y)$ by powers $q_\varepsilon(x)^{-\alpha} q_\varepsilon(y)^{-\alpha}$ of the local kernel density estimate $q_\varepsilon$ before row-stochastic normalization, yielding a one-parameter family of reversible diffusion operators $P_{\varepsilon, \alpha}$ for $\alpha \in [0, 1]$.

Let $(M, g)$ be a compact $m$-dimensional embedded Riemannian submanifold of $\mathbb{R}^D$ with a smooth strictly positive sampling probability density $p \colon M \to (0, +\infty)$, let $\varepsilon > 0$, and let $k_\varepsilon(x, y) = \eta(\|x - y\|_2 / \varepsilon)$ be a strictly positive symmetric radial kernel (such as $k_\varepsilon(x, y) = \exp(-\|x - y\|_2^2 / (4\varepsilon^2))$). Fix a normalization exponent $\alpha \in [0, 1]$.

1. *Local density estimate:* Define $q_\varepsilon(x) = \int_M k_\varepsilon(x, y)\, p(y)\,d\mathrm{vol}_M(y) > 0$ (and in the finite-sample version, $q_{n,\varepsilon}(X_i) = \frac{1}{n} \sum_{j=1}^n k_\varepsilon(X_i, X_j) > 0$).
2. *Anisotropic kernel:* Define the symmetric positive kernel

$$k_\varepsilon^{(\alpha)}(x, y) = \frac{k_\varepsilon(x, y)}{q_\varepsilon(x)^\alpha\, q_\varepsilon(y)^\alpha}.$$

3. *Markov transition operator:* Setting $d_\varepsilon^{(\alpha)}(x) = \int_M k_\varepsilon^{(\alpha)}(x, y)\, p(y)\,d\mathrm{vol}_M(y) > 0$, define the transition kernel and diffusion operator

$$p_{\varepsilon, \alpha}(x, y) = \frac{k_\varepsilon^{(\alpha)}(x, y)}{d_\varepsilon^{(\alpha)}(x)}, \qquad (P_{\varepsilon, \alpha} f)(x) = \int_M p_{\varepsilon, \alpha}(x, y)\, f(y)\, p(y)\,d\mathrm{vol}_M(y).$$

The discrete sample operator $P_{n, \varepsilon, \alpha}$ is defined identically by replacing integration against $p\,d\mathrm{vol}_M$ with empirical averages over $X_1, \dots, X_n$. Because $k_\varepsilon^{(\alpha)}$ is symmetric and positive, $P_{\varepsilon, \alpha}$ is reversible with respect to the stationary distribution proportional to $d_\varepsilon^{(\alpha)}(x)\,p(x)$ and is conjugate to a compact self-adjoint operator on $L^2(M, p\,d\mathrm{vol}_M)$.

## Depends on

- [Geometric epsilon-neighborhood and Gaussian kernel graphs on a submanifold](geometric-epsilon-and-gaussian-kernel-graphs.md)
- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)

## Proof depends on

- [Unnormalized, random-walk, and symmetric normalized geometric graph Laplacians](geometric-graph-laplacians.md)

## Sources

- R. R. Coifman and S. Lafon, [Diffusion maps](https://doi.org/10.1016/j.acha.2006.04.006), *Applied and Computational Harmonic Analysis* 21 (2006), 5–30, §3.1, Equations (7)–(10).
