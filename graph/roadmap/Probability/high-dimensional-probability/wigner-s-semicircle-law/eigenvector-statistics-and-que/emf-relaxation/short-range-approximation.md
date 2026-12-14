# The short-range dynamics approximate the eigenvector moment flow

Up to the horizon of the rate bound, the short-range semigroup of the eigenvector moment flow differs from the full one by at most $C N s / \ell$, for a cutoff $\ell$ above the scale of that bound.

**Lemma.** Fix a particle number $n \ge 1$. Let the rates satisfy the [rate bound](short-and-long-range-decomposition.md) with exponent $\kappa > 0$ and constant $C_{\mathrm{rate}}$, and let the cutoff satisfy $\ell(N) \ge N^{\kappa}$ for every $N$, so that every long-range jump is one the rate bound covers. Then for every configuration $\boldsymbol{\zeta} \in \Omega_n$ and every $s$ with $0 \le s \le 1$,

$$
\bigl\| \bigl(U_{\mathcal{B}}(0, s) - U_{\mathcal{S}}(0, s)\bigr) \delta_{\boldsymbol{\zeta}} \bigr\|_{1, \pi} \le \frac{C N s}{\ell},
$$

where $\|g\|_{1,\pi} = \sum_{\boldsymbol{\zeta}' \in \Omega_n} \pi(\boldsymbol{\zeta}') |g(\boldsymbol{\zeta}')|$ is the norm of $\ell^1(\pi)$, for which both semigroups are contractions, and $C$ depends on $\kappa$, on $n$ and on $C_{\mathrm{rate}}$, and not on the configuration. The source states the bound for all $s \ge 0$ with a constant depending on its rate-bound exponent alone; the rate bound it assumes is given on $[0, 1]$, and the particle number enters the long-range mass.

## Depends on

- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)
- [Duality and reversibility of the eigenvector moment flow](../eigenvector-moment-flow-duality-and-reversibility.md)

## Proof depends on

- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)
- [Reversibility of the short-range eigenvector moment flow](short-range-generator-reversibility.md)

## Expansion

Duhamel's formula writes the difference of the two semigroups applied to $\delta_{\boldsymbol{\zeta}}$ as the time integral of $U_{\mathcal{B}}(s', s) \mathcal{L}(s') U_{\mathcal{S}}(0, s') \delta_{\boldsymbol{\zeta}}$ over $s' \in [0, s]$. Under the rate bound the long-range generator has total mass $O_n(C_{\mathrm{rate}} N/\ell)$, because summing $(j-k)^{-2}$ over $|j - k| > \ell$ gives $O(1/\ell)$ at each site and each of the $n$ particles jumps with weight at most $2n(1+2n)$, and both semigroups are contractions of $\ell^1(\pi)$ by reversibility. A good expansion links a page for the Duhamel formula of a time-dependent generator and one for the contraction property.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 6.1, Lemma 6.1 and its proof.
