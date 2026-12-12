# The short-range dynamics approximate the eigenvector moment flow

Up to time $s$, the short-range semigroup of the eigenvector moment flow differs from the full one by at most $C N s / \ell$ in total variation, for a cutoff $\ell$ above the scale of the rate bound.

**Lemma.** Let the rates satisfy the bound $c_{jk}(s) \le C N (j-k)^{-2}$ for $|j - k| > N^{\xi}$ of the [short-range decomposition](short-and-long-range-decomposition.md), for some $\xi > 0$, and let the cutoff satisfy $\ell \gg N^{\xi}$. Then for every configuration $\boldsymbol{\eta} \in \Omega_n$ and every $s \ge 0$,

$$
\bigl\| \bigl(U_{\mathcal{B}}(0, s) - U_{\mathcal{S}}(0, s)\bigr) \delta_{\boldsymbol{\eta}} \bigr\|_1 \le \frac{C N s}{\ell},
$$

with $C$ depending on $\xi$ alone, and in particular not on the configuration.

## Depends on

- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)

## Proof depends on

- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)

## Expansion

Duhamel's formula writes the difference of the two semigroups applied to $\delta_{\boldsymbol{\eta}}$ as the time integral of $U_{\mathcal{B}}(s', s) \mathcal{L}(s') U_{\mathcal{S}}(0, s') \delta_{\boldsymbol{\eta}}$ over $s' \in [0, s]$. Under the rate bound the long-range generator has total mass $O(N/\ell)$, because summing $(j-k)^{-2}$ over $|j - k| > \ell$ gives $O(1/\ell)$ at each site, and both semigroups are contractions for the $\ell^1$ norm. A complete expansion states the Duhamel formula and the contraction property as pages of their own.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 6.1, Lemma 6.1 and its proof.
