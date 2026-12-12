# Short-range and long-range parts of the eigenvector moment flow

Splitting the jumps of the eigenvector moment flow at a cutoff distance $\ell$ gives a short-range generator, which keeps the reversibility of the flow, and a long-range remainder.

Fix $N \ge 2$, a particle number $n \ge 1$ and an eigenvalue path $\boldsymbol{\lambda}$, and let $\mathcal{B}(s)$ be the [eigenvector moment flow generator](../dyson-eigenvector-flow-and-moment-flow.md) on $\Omega_n$, with rates $c_{jk}(s) = (N(\lambda_j(s) - \lambda_k(s))^2)^{-1}$. For a cutoff $1 \ll \ell \ll N$ write $\mathcal{B}(s) = \mathcal{S}(s) + \mathcal{L}(s)$, where

$$
(\mathcal{S}(s) g)(\boldsymbol{\eta}) = \sum_{|j - k| \le \ell} c_{jk}(s)\, 2\eta_j (1 + 2\eta_k) \bigl(g(\boldsymbol{\eta}^{jk}) - g(\boldsymbol{\eta})\bigr),
$$

$$
(\mathcal{L}(s) g)(\boldsymbol{\eta}) = \sum_{|j - k| > \ell} c_{jk}(s)\, 2\eta_j (1 + 2\eta_k) \bigl(g(\boldsymbol{\eta}^{jk}) - g(\boldsymbol{\eta})\bigr),
$$

the sums running over ordered pairs of distinct sites and $\boldsymbol{\eta}^{jk}$ moving one particle from $j$ to $k$; these are the coefficients of the real symmetric case $\beta = 1$, and for $\beta = 2$ the factor $2\eta_j(1 + 2\eta_k)$ is $\eta_j(1 + \eta_k)$, as on the [generator's page](../dyson-eigenvector-flow-and-moment-flow.md). The source states Sections 4 to 7 for $\beta = 1$ and says that the Hermitian case follows by the same arguments with notational changes. Write $U_{\mathcal{B}}(s, t)$ and $U_{\mathcal{S}}(s, t)$ for the time-ordered semigroups of the two generators, so that $\partial_t U_{\mathcal{S}}(s, t) = \mathcal{S}(t) U_{\mathcal{S}}(s, t)$ with $U_{\mathcal{S}}(s, s) = \mathrm{Id}$, and likewise for $\mathcal{B}$.

Like $\mathcal{B}(s)$, the short-range generator $\mathcal{S}(s)$ is reversible with respect to the equilibrium measure $\pi$ of the eigenvector moment flow, since that reversibility holds for every symmetric family of rates.

The estimates of this topic use the rate bound: there are $\xi > 0$ and $C$ with

$$
c_{jk}(s) \le \frac{C N}{(j - k)^2} \qquad \text{for all } |j - k| > N^{\xi} \text{ and } 0 \le s \le 1,
$$

which for a generalized Wigner matrix holds, for every $\xi > 0$, with probability $1 - e^{-c(\log N)^2}$ for some $c > 0$.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)

## Proof depends on

- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 6.1, equations (6.1) and (6.2) with the semigroups defined after them, and Proposition 3.2 for the reversibility of symmetric rates.
