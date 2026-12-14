# The resolvent control events of the eigenvector moment flow

The relaxation estimates for the eigenvector moment flow hold on an event on which the isotropic local semicircle law and the averaged local law hold uniformly in time, and on the set of initial data and eigenvalue paths that make that event likely.

Fix $N \ge 2$, $\beta \in \{1, 2\}$ and a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$. Let $H(t) = H(0) + N^{-1/2} B(t)$ be the matrix Dyson Brownian motion of the [eigenvector flow](../dyson-eigenvector-flow-and-moment-flow.md) from a generalized Wigner initial matrix $H(0)$, where for $\beta = 1$ the matrix $B$ is symmetric with $B_{ij}$ for $i < j$ and $B_{ii}/\sqrt{2}$ independent standard Brownian motions, and for $\beta = 2$ the same with Hermitian noise and the factor $(2N)^{-1/2}$ in place of $N^{-1/2}$. The matrix is rescaled as the source does from its Section 4.2 on: it is replaced by $\alpha(t) H(t)$ with $\alpha(t) = \bigl(1 + \tfrac{N+1}{N} t\bigr)^{-1/2}$ and the time by $u(t) = \int_0^t \alpha(s)^{-2}\,ds$. Since the variances of $H(t)$ are $\sigma_{ij}^2 + t/N$ off the diagonal and $\sigma_{ii}^2 + 2t/N$ on it, every row of the variance profile then sums to $1$ again, so the rescaled matrix is a generalized Wigner ensemble at every time and the events below may compare with the fixed semicircle law; the rescaling leaves the eigenvector moment flow's rates as they are. Write $\lambda_1(t) < \dots < \lambda_N(t)$ for its eigenvalues, $\mathbf{u}_1(t), \dots, \mathbf{u}_N(t)$ for an orthonormal eigenbasis, $G(z) = (H(t) - z)^{-1}$ for its resolvent, $m(z) = \int \varrho(s)(s - z)^{-1}\,ds$ for the Stieltjes transform of the semicircle law $\varrho$, and $\gamma_k$ for the classical eigenvalue locations of $\varrho$. For $\omega > 0$ put

$$
S(\omega, N) = \{ z = E + i\eta \in \mathbb{C} : |E| \le \omega^{-1},\ N^{-1+\omega} \le \eta \le \omega^{-1} \}.
$$

- For $\omega > \xi > 0$, the event $A_1(\mathbf{q}, \omega, \xi, N)$ holds when, for every $t \in [0, 1]$ and every $z = E + i\eta \in S(\omega, N)$,

    $$
    \bigl|\langle \mathbf{q}, G(z)\mathbf{q}\rangle - m(z)\bigr| < N^{\xi}\left(\sqrt{\frac{\operatorname{Im} m(z)}{N\eta}} + \frac{1}{N\eta}\right),
    \qquad
    \left|\frac{1}{N}\operatorname{tr} G(z) - m(z)\right| < \frac{N^{\xi}}{N\eta}.
    $$

- The event $A_2(\omega, N)$ holds when the eigenvalues obey the rigidity bound

    $$
    |\lambda_k(t) - \gamma_k| < N^{-2/3+\omega}\,\hat{k}^{-1/3} \qquad \text{for all } t \in [0, 1] \text{ and } k \in [\![1, N]\!],
    $$

    where $\hat{k} = \min(k, N+1-k)$, and the event $A_3(\omega, N)$ holds when $\langle \mathbf{q}, \mathbf{u}_k(t)\rangle^2 < N^{-1+\omega}$ for all $t \in [0, 1]$ and $k \in [\![1, N]\!]$. That $A_1$ is contained in both is [a page of its own](resolvent-control-events-contain-rigidity.md).

- For $\nu > 0$, the event $A(\mathbf{q}, \omega, \xi, \nu, N)$ is the set of pairs $(H(0), \boldsymbol{\lambda})$ of an initial matrix and an eigenvalue path for which the probability of $A_1(\mathbf{q}, \omega, \xi, N)$, conditionally on $H(0)$ and $\boldsymbol{\lambda}$, exceeds $1 - N^{-\nu}$.

For a generalized Wigner initial matrix these events are overwhelmingly likely, which is the subject of [their own page](resolvent-control-events-are-likely.md).

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Classical semicircle eigenvalue locations](../../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)
- [Stability of the semicircle self-consistent equation](../../local-laws-and-rigidity/stieltjes-transform-stability-semicircle.md)

## Proof depends on

None.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 4, equations (4.1), (4.4), (4.5), (4.6) and (4.7), with Definition 2.1 and equation (2.1) for the matrix flow and its Brownian normalization, and Section 4.2 for the rescaling that keeps it a generalized Wigner ensemble.
