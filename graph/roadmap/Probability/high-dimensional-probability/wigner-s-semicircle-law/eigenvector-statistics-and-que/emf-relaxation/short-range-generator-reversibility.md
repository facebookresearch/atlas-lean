# Reversibility of the short-range eigenvector moment flow

The short-range generator of the eigenvector moment flow, and every generator built from a symmetric family of rates, is reversible with respect to the equilibrium measure of the flow.

**Lemma.** Fix $N \ge 2$ and a particle number $n \ge 1$, let $(a_{jk})_{j \ne k}$ be real numbers with $a_{jk} = a_{kj}$, and let

$$
(\mathcal{A} g)(\boldsymbol{\zeta}) = \sum_{j \ne k} a_{jk}\, 2\zeta_j (1 + 2\zeta_k) \bigl(g(\boldsymbol{\zeta}^{jk}) - g(\boldsymbol{\zeta})\bigr)
$$

on functions of configurations $\boldsymbol{\zeta} \in \Omega_n$, the sum running over ordered pairs of distinct sites. Then $\mathcal{A}$ is reversible with respect to the equilibrium measure $\pi$ of the [eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md): $\pi(\boldsymbol{\zeta}) (\mathcal{A} g)(\boldsymbol{\zeta}) h(\boldsymbol{\zeta})$ summed over $\boldsymbol{\zeta}$ is symmetric in $g$ and $h$. In particular the short-range generator $\mathcal{S}(s)$ of the [short-range decomposition](short-and-long-range-decomposition.md), whose rates are $c_{jk}(s)$ for $|j - k| \le \ell$ and $0$ beyond, is reversible with respect to $\pi$.

## Depends on

- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)
- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)

## Proof depends on

- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)

## Proof outline

Reversibility of a jump generator with respect to $\pi$ is detailed balance: the flux from $\boldsymbol{\zeta}$ to $\boldsymbol{\zeta}^{jk}$ equals the flux back. The equilibrium measure of the duality page satisfies

$$
\pi(\boldsymbol{\zeta})\, \zeta_j (1 + 2\zeta_k) = \pi(\boldsymbol{\zeta}^{jk})\, \zeta^{jk}_k (1 + 2\zeta^{jk}_j),
$$

which involves the configuration alone and not the rates; multiplying by $2a_{jk} = 2a_{kj}$ gives the detailed balance of $\mathcal{A}$ for every pair of sites, and summing over pairs gives the symmetry of $\sum_{\boldsymbol{\zeta}} \pi(\boldsymbol{\zeta}) (\mathcal{A} g)(\boldsymbol{\zeta}) h(\boldsymbol{\zeta})$ in $g$ and $h$. The proof of reversibility for the eigenvector moment flow on the duality page is this computation with its own symmetric rates.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 6.1, the sentence after equation (6.2) that the proof of Proposition 3.2 applies to any symmetric rates, with Proposition 3.2 itself.
