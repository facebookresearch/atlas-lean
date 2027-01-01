# Short-range and long-range parts of the eigenvector moment flow

Splitting the jumps of the eigenvector moment flow at a cutoff distance $\ell$ gives a short-range generator, which keeps the reversibility of the flow, and a long-range remainder.

Fix $N \ge 2$, a particle number $n \ge 1$ and an eigenvalue path $\boldsymbol{\lambda}$, and let $\mathcal{B}(s)$ be the generator of the [eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md) on $\Omega_n$ for the matrix flow of the [resolvent control events](resolvent-control-events.md), with rates $c_{jk}(s) = (N(\lambda_j(s) - \lambda_k(s))^2)^{-1}$. For a cutoff $\ell$ write $\mathcal{B}(s) = \mathcal{S}(s) + \mathcal{L}(s)$, where

$$
(\mathcal{S}(s) g)(\boldsymbol{\zeta}) = \sum_{|j - k| \le \ell} c_{jk}(s)\, \zeta_j (1 + 2\zeta_k) \bigl(g(\boldsymbol{\zeta}^{jk}) - g(\boldsymbol{\zeta})\bigr),
$$

$$
(\mathcal{L}(s) g)(\boldsymbol{\zeta}) = \sum_{|j - k| > \ell} c_{jk}(s)\, \zeta_j (1 + 2\zeta_k) \bigl(g(\boldsymbol{\zeta}^{jk}) - g(\boldsymbol{\zeta})\bigr),
$$

the sums running over ordered pairs of distinct sites and $\boldsymbol{\zeta}^{jk}$ moving one particle from $j$ to $k$ when $\zeta_j \ge 1$, the terms with $\zeta_j = 0$ being zero; these are the coefficients of the real symmetric case $\beta = 1$, and for $\beta = 2$ the factor $\zeta_j(1 + 2\zeta_k)$ is $\zeta_j(1 + \zeta_k)$. For $\beta = 1$ the [generator's page](../dyson-eigenvector-flow-and-moment-flow.md) writes $2\zeta_j(1 + 2\zeta_k)$, which is twice the rate at the noise normalization used here: with $z_j = \sqrt{N}\langle \mathbf{q}, \mathbf{u}_j\rangle$, Itô's formula applied to the eigenvector equation of that page gives $z_j^2$ the drift $\sum_{k \ne j} c_{jk}(z_k^2 - z_j^2)$, which is the one-particle generator with coefficient $1$. The source states Sections 4 to 7 for $\beta = 1$ and says that the Hermitian case follows by the same arguments with notational changes. Write $U_{\mathcal{B}}(s, t)$ and $U_{\mathcal{S}}(s, t)$ for the time-ordered semigroups of the two generators, so that $\partial_t U_{\mathcal{S}}(s, t) = \mathcal{S}(t) U_{\mathcal{S}}(s, t)$ with $U_{\mathcal{S}}(s, s) = \mathrm{Id}$, and likewise for $\mathcal{B}$.

The estimates of this topic are made under the **rate bound** with exponent $\kappa > 0$ and constant $C_{\mathrm{rate}}$:

$$
c_{jk}(s) \le \frac{C_{\mathrm{rate}} N}{(j - k)^2} \qquad \text{for all } |j - k| > N^{\kappa} \text{ and } 0 \le s \le 1 .
$$

That a generalized Wigner matrix satisfies it is [a page of its own](quadratic-decay-of-the-jump-rates.md), as is the [reversibility](short-range-generator-reversibility.md) of $\mathcal{S}(s)$ with respect to the equilibrium measure $\pi$ of the flow.

The cutoff is a sequence $\ell = \ell(N)$ with $\ell(N)/N \to 0$ and $\ell(N) \ge N^{\kappa}$; the pages that use it say which further bounds they need.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md): the matrix flow and its normalization

## Proof depends on

None.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 6.1, equations (6.1) and (6.2) with the semigroups defined after them.
