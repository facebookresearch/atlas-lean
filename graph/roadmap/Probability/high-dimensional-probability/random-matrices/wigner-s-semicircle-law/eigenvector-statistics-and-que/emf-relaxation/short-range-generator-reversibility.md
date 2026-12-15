# Reversibility of the short-range eigenvector moment flow

The short-range generator of the eigenvector moment flow, and every generator built from a symmetric family of rates, is reversible with respect to the equilibrium measure of the flow.

**Lemma.** Fix $N \ge 2$, $\beta \in \{1, 2\}$ and a particle number $n \ge 1$, let $(a_{jk})_{j \ne k}$ be real numbers with $a_{jk} = a_{kj}$, and let

$$
(\mathcal{A} g)(\boldsymbol{\zeta}) = \sum_{j \ne k} a_{jk}\, w_\beta(\boldsymbol{\zeta}; j, k) \bigl(g(\boldsymbol{\zeta}^{jk}) - g(\boldsymbol{\zeta})\bigr),
\qquad
w_1(\boldsymbol{\zeta}; j, k) = \zeta_j (1 + 2\zeta_k), \quad w_2(\boldsymbol{\zeta}; j, k) = \zeta_j (1 + \zeta_k),
$$

on functions of configurations $\boldsymbol{\zeta} \in \Omega_n$, the sum running over ordered pairs of distinct sites and the terms with $\zeta_j = 0$ being zero; these are the coefficients of the eigenvector moment flow for the two symmetry classes, at the normalization of the [short-range decomposition](short-and-long-range-decomposition.md). Then $\mathcal{A}$ is reversible with respect to the equilibrium measure $\pi(\boldsymbol{\zeta}) = \prod_x \phi_\beta(\zeta_x)$ of the [eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md), where $\phi_1(m) = (2m-1)!!/(2m)!!$ and $\phi_2 \equiv 1$: $\pi(\boldsymbol{\zeta}) (\mathcal{A} g)(\boldsymbol{\zeta}) h(\boldsymbol{\zeta})$ summed over $\boldsymbol{\zeta}$ is symmetric in $g$ and $h$. In particular the short-range generator $\mathcal{S}(s)$ of the [short-range decomposition](short-and-long-range-decomposition.md), whose rates are $c_{jk}(s)$ for $|j - k| \le \ell$ and $0$ beyond, is reversible with respect to $\pi$.

## Depends on

- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)
- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)

## Proof depends on

- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)

## Proof outline

Reversibility of a jump generator with respect to $\pi$ is detailed balance: the flux from $\boldsymbol{\zeta}$ to $\boldsymbol{\zeta}^{jk}$ equals the flux back. The equilibrium measure of the duality page satisfies, for $\zeta_j \ge 1$,

$$
\pi(\boldsymbol{\zeta})\, w_\beta(\boldsymbol{\zeta}; j, k) = \pi(\boldsymbol{\zeta}^{jk})\, w_\beta(\boldsymbol{\zeta}^{jk}; k, j),
$$

which involves the configuration alone and not the rates: for $\beta = 1$ it follows from the ratio $\pi(\boldsymbol{\zeta}^{jk})/\pi(\boldsymbol{\zeta}) = \frac{2\zeta_j}{2\zeta_j - 1} \cdot \frac{2\zeta_k + 1}{2\zeta_k + 2}$, and for $\beta = 2$, where $\pi \equiv 1$, it reads $\zeta_j (1 + \zeta_k) = (\zeta_k + 1)\zeta_j$. Multiplying by $a_{jk} = a_{kj}$ gives the detailed balance of $\mathcal{A}$ for every pair of sites, and summing over pairs gives the symmetry of $\sum_{\boldsymbol{\zeta}} \pi(\boldsymbol{\zeta}) (\mathcal{A} g)(\boldsymbol{\zeta}) h(\boldsymbol{\zeta})$ in $g$ and $h$. The proof of reversibility for the eigenvector moment flow on the duality page is this computation with its own symmetric rates; its factor $2$ in $w_1$ multiplies both sides.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 6.1, the sentence after equation (6.2) that the proof of Proposition 3.2 applies to any symmetric rates, with Proposition 3.2 itself.
