# Varadhan's small-time asymptotics of the heat kernel

As the time tends to zero, the logarithm of the heat kernel of a uniformly elliptic operator with smooth bounded coefficients, multiplied by twice the time, tends to minus the squared Riemannian distance.

**Theorem (Varadhan).** Let $a=(a_{ij})$ be a smooth, bounded, symmetric matrix function on $\mathbb R^d$ with bounded derivatives and $\lambda|\xi|^2\le\xi^\top a(x)\xi\le\lambda^{-1}|\xi|^2$ for some $\lambda>0$, let $b$ be smooth and bounded with bounded derivatives, and let $p_t(x,y)$ be the fundamental solution of $\partial_t u=\tfrac12\sum_{i,j}a_{ij}\partial_{ij}u+\sum_ib_i\partial_iu$. Let $d(x,y)$ be the distance on $\mathbb R^d$ for the Riemannian metric $a(x)^{-1}$. Then, uniformly for $(x,y)$ in compact subsets of $\mathbb R^d\times\mathbb R^d$,

$$\lim_{t\downarrow0}\,2t\log p_t(x,y)=-d(x,y)^2 .$$

## Expansion

Interpret p_t as the transition density of the diffusion and rescale time to obtain a small-noise problem. Apply the Freidlin-Wentzell large deviation principle, whose rate function is half the Riemannian energy, to get matching bounds for the probability of being near y at time t. Convert probability estimates into pointwise density estimates using Gaussian-type upper and lower bounds and the Harnack inequality for the parabolic equation.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](../feynman-kac-and-stroock-varadhan/stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [Freidlin–Wentzell large deviation principle for small-noise diffusions](../../../large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/freidlin-wentzell-ldp-for-small-noise-sdes.md)
- [Schilder's theorem for small-noise Brownian motion](../../../large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/schilder-theorem-for-small-noise-brownian-motion.md)

## Sources

- S. R. S. Varadhan, On the behavior of the fundamental solution of the heat equation with variable coefficients, Communications on Pure and Applied Mathematics 20 (1967), 431-455, <https://doi.org/10.1002/cpa.3160200210>.
