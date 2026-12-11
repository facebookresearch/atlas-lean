# Mayer virial expansion and the second virial coefficient

Inverting the convergent density–activity series $\rho(z) = z\,\partial_z(\beta p)$ at low density yields the analytic Mayer virial equation of state $\beta p(\beta,\rho) = \rho + \sum_{k\ge 2} B_k(\beta)\rho^k$, with exact second virial coefficient $B_2(\beta) = -\frac{1}{2}\int f_\beta(0,x)\,dx$.

Let $\Phi : \mathbb{R}^d \to (-\infty, +\infty]$ satisfy the hypotheses of the Mayer cluster-expansion convergence theorem at inverse temperature $\beta > 0$, with stability constant $B \ge 0$ and Mayer integral $C(\beta) = \int_{\mathbb{R}^d} |e^{-\beta\Phi(x)} - 1|\,dx < \infty$. On the disk $|z| < R(\beta) = (e^{2\beta B + 1} C(\beta))^{-1}$, the grand-canonical pressure and equilibrium density are given by the convergent power series

$$
\beta p(\beta, z) = \sum_{n=1}^{\infty} b_n(\beta)\, z^n,
\qquad
\rho(\beta, z) = z \frac{\partial}{\partial z} (\beta p(\beta, z)) = \sum_{n=1}^{\infty} n\, b_n(\beta)\, z^n,
$$

with $b_1(\beta) = 1$ and $b_2(\beta) = \frac{1}{2} \int_{\mathbb{R}^d} f_\beta(0, x)\, dx$.

**Theorem (Lebowitz–Penrose, 1964; Ruelle, 1969).**

1. (Convergent virial series.) Since $\rho(\beta, 0) = 0$ and $\partial_z \rho(\beta, 0) = b_1(\beta) = 1 \neq 0$, Lagrange inversion yields a positive radius $\rho_0(\beta) > 0$ (explicitly $\rho_0(\beta) \ge 0.14476\, (e^{2\beta B} C(\beta))^{-1}$ for $C(\beta) > 0$) on which $z = z(\beta, \rho)$ is analytic in $\rho$ and the pressure satisfies the convergent virial expansion

$$
\beta p(\beta, \rho) = \rho + \sum_{k=2}^{\infty} B_k(\beta)\, \rho^k
\qquad (|\rho| < \rho_0(\beta)).
$$

2. (Second virial coefficient.) The leading correction to the ideal-gas law $\beta p = \rho$ is

$$
B_2(\beta) = -b_2(\beta) = -\frac{1}{2} \int_{\mathbb{R}^d} \big(e^{-\beta \Phi(x)} - 1\big)\, dx.
$$

In particular, for hard spheres of diameter $a > 0$ in $d = 3$ ($\Phi(x) = +\infty$ for $|x| < a$ and $0$ for $|x| \ge a$), $B_2(\beta) = \frac{2\pi}{3} a^3$, four times the volume of a single sphere.

## Depends on

- [Convergence of the Mayer cluster expansion for continuum gases](mayer-cluster-expansion-and-convergence.md): convergent Mayer cluster series for $\beta p(\beta, z)$ on $|z| < R(\beta)$
- [Mayer f-function and Ursell cluster functions](mayer-f-function-and-ursell-functions.md): Mayer $f$-function and $b_1, b_2$

## Proof depends on

- [Convergence of the Mayer cluster expansion for continuum gases](mayer-cluster-expansion-and-convergence.md): analyticity and coefficient bounds for $\rho(z)$ and $\beta p(z)$

## Sources

- J. L. Lebowitz and O. Penrose, "Convergence of virial expansions", *Journal of Mathematical Physics* 5 (1964), 841–847, Theorem 1, [doi:10.1063/1.1704186](https://doi.org/10.1063/1.1704186).
- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 4, §4.4.4, [doi:10.1142/4090](https://doi.org/10.1142/4090).
