# The resolvent control events of the eigenvector moment flow

The relaxation estimates for the eigenvector moment flow hold on an event on which the isotropic local semicircle law and the averaged local law hold uniformly in time, and on the set of initial data and eigenvalue paths that make that event likely.

Fix $N \ge 2$, $\beta \in \{1, 2\}$ and a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$. Let $H(t) = H(0) + N^{-1/2} B(t)$ be the matrix Dyson Brownian motion of the [eigenvector flow](../dyson-eigenvector-flow-and-moment-flow.md) from a generalized Wigner initial matrix $H(0)$ with variances $\sigma_{ij}^2$, driven by a matrix Brownian motion $B$ independent of $H(0)$: for $\beta = 1$ the matrix $B$ is symmetric with $B_{ij}$ for $i < j$ and $B_{ii}/\sqrt{2}$ independent standard Brownian motions, and for $\beta = 2$ it is Hermitian with $\operatorname{Re} B_{ij}$ and $\operatorname{Im} B_{ij}$ for $i < j$ and $B_{ii}/\sqrt{2}$ independent standard Brownian motions, with the factor $(2N)^{-1/2}$ in place of $N^{-1/2}$. The entries of $H(t)$ then have variances $\sigma_{ij}^2 + t/N$ off the diagonal and $\sigma_{ii}^2 + 2t/N$ on it for $\beta = 1$, and $\sigma_{ij}^2 + t/N$ throughout for $\beta = 2$, so every row of the variance profile sums to $1 + c_\beta t$, with $c_1 = (N+1)/N$ and $c_2 = 1$. These pages assume that $H(0)$ has almost surely simple spectrum, as the eigenvector flow needs at $t = 0$. An initial matrix with discrete entries can have repeated eigenvalues; for it the flow is started at an arbitrarily small time $t_0 > 0$ instead, where $H(t_0)$ has almost surely simple spectrum and, once rescaled as below, is again a generalized Wigner matrix. The observable $f_t$ of the moment flow is formed from $z_k = \sqrt{N}\langle \mathbf{q}, \mathbf{u}_k\rangle$ for $\beta = 1$ and from $z_k = \sqrt{2N}\langle \mathbf{q}, \mathbf{u}_k\rangle$ for $\beta = 2$, to which the denominator $\prod_k 2^{\eta_k}\eta_k!$ of the [eigenvector flow page](../dyson-eigenvector-flow-and-moment-flow.md) belongs; the average of $f_t$ over the $N$ one-particle configurations is then $1$. These pages use the rescaled flow

$$
\tilde H(t) = \chi(t)\, H(u(t)), \qquad u(t) = \frac{e^{c_\beta t} - 1}{c_\beta}, \qquad \chi(t) = e^{-c_\beta t/2} = \bigl(1 + c_\beta u(t)\bigr)^{-1/2}.
$$

Since $u'(t) = \chi(t)^{-2}$, the time change undoes the factor $\chi(t)^{-2}$ that the scaling puts on the moment flow's rates $1/(N(\lambda_i - \lambda_j)^2)$, so the eigenvector moment flow along $\tilde H$ is that of $H$ run in the time $u(t)$; and since $\chi(t)^2 (1 + c_\beta u(t)) = 1$, every row of the variance profile of $\tilde H(t)$ sums to $1$, so $\tilde H(t)$ is a generalized Wigner matrix at every time and the events below may compare with the fixed semicircle law. Equivalently, $\tilde H$ solves $d\tilde H = dW - \tfrac{c_\beta}{2} \tilde H\, dt$ with $W$ normalized as $N^{-1/2} B$ (as $(2N)^{-1/2} B$ for $\beta = 2$): the matrix Ornstein–Uhlenbeck flow of the [Gaussian-divisible page](../../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md), with the drift coefficient multiplied by $c_\beta$. The source's Section 4.2 writes the scaling in the additive time, $(1 + \tfrac{N+1}{N} t)^{-1/2}$, with the same time change $\int_0^t (\cdot)^{-2}$; read literally, that pair keeps either the rates or the normalization but not both, and the pair above keeps both.

The time $t \in [0, 1]$ in the events below is the time of $\tilde H$. Write $\lambda_1(t) < \dots < \lambda_N(t)$ for the eigenvalues of $\tilde H(t)$, almost surely distinct for all $t \in [0, 1]$ at once, $\mathbf{u}_1(t), \dots, \mathbf{u}_N(t)$ for an orthonormal eigenbasis, $G(z) = (\tilde H(t) - z)^{-1}$ for its resolvent, $m(z) = \int \varrho(s)(s - z)^{-1}\,ds$ for the Stieltjes transform of the semicircle law $\varrho$, and $\gamma_k$ for the classical eigenvalue locations of $\varrho$. For $\omega > 0$ put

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

    where $\hat{k} = \min(k, N+1-k)$, and the event $A_3(\omega, N)$ holds when $|\langle \mathbf{q}, \mathbf{u}_k(t)\rangle|^2 < N^{-1+\omega}$ for all $t \in [0, 1]$ and $k \in [\![1, N]\!]$.

- For $\nu > 0$, the event $A(\mathbf{q}, \omega, \xi, \nu, N)$ is the set of pairs $(H(0), \boldsymbol{\lambda})$ of an initial matrix and an eigenvalue path such that the path lies in $A_2(\omega, N)$ and the probability of $A_1(\mathbf{q}, \omega, \xi, N) \cap A_3(\omega, N)$, conditionally on $H(0)$ and $\boldsymbol{\lambda}$, exceeds $1 - N^{-\nu}$.

The source's (4.7) defines $A$ through $A_1$ alone, and says after (4.6) that $A_1 \subset A_2 \cap A_3$ by standard arguments; its proofs then work on $A_1 \cap A_2 \cap A_3$. That inclusion fails at the spectral edge, where $A_1$ does not rule out an eigenvalue far from the semicircle's support, so this page puts $A_2$ and $A_3$ into $A$ directly.

For a generalized Wigner initial matrix these events are overwhelmingly likely, which is the subject of [their own page](resolvent-control-events-are-likely.md).

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Classical semicircle eigenvalue locations](../../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)
- [Stability of the semicircle self-consistent equation](../../local-laws-and-rigidity/stieltjes-transform-stability-semicircle.md)

## Proof depends on

None.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 4, equations (4.1), (4.4), (4.5), (4.6), (4.7) and the remark after (4.6), the proof of Theorem 4.3 for the restriction to $A_1 \cap A_2 \cap A_3$, with Definition 2.1 and equation (2.1) for the matrix flow and its Brownian normalization, and Section 4.2 for the rescaling that keeps it a generalized Wigner ensemble.
