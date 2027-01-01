# Eigenvalues of the matrix Ornstein–Uhlenbeck process follow Ornstein–Uhlenbeck Dyson Brownian motion

Fix $N \ge 2$ and $\beta \in \{1, 2\}$. On a filtered probability space $(\Omega, \mathcal F, (\mathcal F_t)_{t \ge 0}, \mathbb P)$ let $B$ be a real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) matrix $(\mathcal F_t)$-Brownian motion with the normalization of the page on [the eigenvalues of matrix Brownian motion](dyson-brownian-motion-of-matrix-eigenvalues.md), let $H_0$ be an $\mathcal F_0$-measurable random real symmetric or complex Hermitian matrix, and let $(H_t)_{t \ge 0}$ be the [matrix Ornstein–Uhlenbeck process](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)

$$
dH_t = dB(t) - \frac12 H_t \, dt
$$

started at $H_0$. Put $\sigma(t) = e^t - 1$ and $W(s) = \int_0^{\log(1+s)} e^{u/2} \, dB(u)$ for $s \ge 0$.

1. $W$ is a matrix Brownian motion with the same normalization, for the filtration $(\mathcal F_{\log(1+s)})_{s \ge 0}$, and $H_t = e^{-t/2} \bigl(H_0 + W(\sigma(t))\bigr)$ for all $t \ge 0$.
2. Let $\mu(s)$ be the ordered eigenvalues of $H_0 + W(s)$ and $\lambda(t)$ those of $H_t$, so that $\lambda(t) = e^{-t/2} \mu(\sigma(t))$. There is a standard $N$-dimensional $(\mathcal F_t)$-Brownian motion $\tilde B$ such that almost surely $\lambda_1(t) < \dots < \lambda_N(t)$ for all $t > 0$, and

    $$
    d\lambda_i(t) = \sqrt{\frac{2}{\beta N}} \, d\tilde B^i_t + \Bigl(\frac1N \sum_{j \ne i} \frac{1}{\lambda_i(t) - \lambda_j(t)} - \frac12 \lambda_i(t)\Bigr) dt, \qquad 1 \le i \le N,
    $$

    the [Ornstein–Uhlenbeck form of the Dyson equation](dyson-brownian-motion-sde.md), in the same sense in which the ordered eigenvalues of matrix Brownian motion solve the Dyson equation without drift.

## Depends on

- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](dyson-brownian-motion-of-matrix-eigenvalues.md), for the normalization of matrix Brownian motion

## Proof depends on

- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](dyson-brownian-motion-of-matrix-eigenvalues.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)
- [Lévy's characterization of multidimensional Brownian motion](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)
- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Expansion

A good expansion separates the deterministic time change of the matrix Brownian motion in item 1 from the transfer of the eigenvalue equation in item 2.

## Related topics

- [Microscopic-height relaxation of Wigner log-characteristic polynomials](../log-correlated-characteristic-polynomials/wigner-maxima-and-rigidity/wigner-log-characteristic-microscopic-relaxation.md)

## Sources

- The form given here and its proof, by a time change from the case without drift, are derived here.
