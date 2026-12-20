# Dyson Brownian motion stochastic differential equation

Dyson Brownian motion of inverse temperature $\beta \ge 1$ is the $N$-particle interacting diffusion on the open Weyl chamber $\lambda_1 < \dots < \lambda_N$ driven by Brownian motions with logarithmic Coulomb repulsion $\frac{1}{N} \sum_{j \ne i} (\lambda_i - \lambda_j)^{-1}$.

Fix an integer $N \ge 2$ and parameter $\beta \ge 1$, and let $\Delta_N = \{x \in \mathbb{R}^N : x_1 < x_2 < \dots < x_N\}$ be the open Weyl chamber. Let $(B_t^1, \dots, B_t^N)_{t \ge 0}$ be a standard $N$-dimensional Brownian motion. The **Dyson Brownian motion SDE** (free version) for a $\overline{\Delta_N}$-valued continuous adapted process $\lambda(t) = (\lambda_1(t), \dots, \lambda_N(t))$ is

$$
d\lambda_i(t) = \sqrt{\frac{2}{\beta N}}\, dB_t^i + \frac{1}{N} \sum_{j \ne i} \frac{dt}{\lambda_i(t) - \lambda_j(t)}, \qquad 1 \le i \le N.
$$

Adding the confining Ornstein–Uhlenbeck drift $-\frac{1}{2}\lambda_i(t)\,dt$ defines **stationary (Ornstein–Uhlenbeck) Dyson Brownian motion**, for which the Gaussian $\beta$-ensemble joint eigenvalue density is reversible and invariant.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../../stochastic-calculus/sde-lipschitz-exists-unique.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](gaussian-ensembles-joint-eigenvalue-density.md)

## Proof depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../../../stochastic-calculus/sde-lipschitz-exists-unique.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](gaussian-ensembles-joint-eigenvalue-density.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Equation (4.3.3).
- F. J. Dyson, *A Brownian-motion model for the eigenvalues of a random matrix*, J. Math. Phys. 3 (1962), 1191–1198, [AIP](https://doi.org/10.1063/1.1703862).
