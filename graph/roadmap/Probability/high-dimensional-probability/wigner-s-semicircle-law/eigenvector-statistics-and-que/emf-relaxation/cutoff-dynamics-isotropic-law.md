# The isotropic law for the cutoff eigenvector moment flow

The short-range, bulk-flattened dynamics of the eigenvector moment flow still average to the semicircle law: the resolvent average of the cutoff observable is the imaginary part of the Stieltjes transform, up to the local-law error and a term from the cutoff.

Fix $\varepsilon > 0$, a time $t = N^{-1+\varepsilon}$ and a cutoff $\ell = N^{\delta} N t$ for some $\delta > 0$. Let $g_t$ solve the cutoff dynamics: the [short-range flow](short-and-long-range-decomposition.md) $\mathcal{S}$ started from the eigenvector moment flow's initial data, flattened to the value $1$ outside the bulk. Write $m$ for the Stieltjes transform of the semicircle law and $\eta = \operatorname{Im} z$.

**Lemma (deterministic).** There are $\omega_0, \xi_0 > 0$ such that the following holds for all $0 < \omega < \omega_0$ and $0 < \xi < \xi_0$. Assume the matrix path lies in the event $A_1(\mathbf{q}, \omega, \xi, N)$ of the [resolvent control events](resolvent-control-events.md) and that the finite speed of propagation estimate holds along it, and let $z$ satisfy $-3 < \operatorname{Re} z < 3$ and $N^{-1+2\omega} < \operatorname{Im} z < \min(N^{-1+\delta/2}, N^{-3/4})$. Then, with one particle,

$$
\left| \operatorname{Im} \sum_{k=1}^N \frac{1}{N} \frac{g_t(k)}{z - \lambda_k} - \operatorname{Im} m(z) \right|
\le C N^{\xi+\omega} \left( \sqrt{\frac{\operatorname{Im} m(z)}{N\eta}} + \frac{1}{N\eta} \right) + C \frac{\ell N^{2\omega}}{N},
$$

and, with $n$ particles, for an index $k_0$, $z = \lambda_{k_0} + i\eta$ and any configuration $\boldsymbol{\eta}$ carrying a particle at $k_0$,

$$
\left| \operatorname{Im} \sum_{k=1}^N \frac{1}{N} \frac{g_t(\boldsymbol{\eta}^{k_0 k})}{z - \lambda_k} - \operatorname{Im} m(z) \bigl( a_{\boldsymbol{\eta}} f_t(\boldsymbol{\eta} \setminus k_0) + (1 - a_{\boldsymbol{\eta}}) \bigr) \right|
\le C N^{\xi+n\omega} \left( \sqrt{\frac{\operatorname{Im} m(z)}{N\eta}} + \frac{1}{N\eta} \right) + C \frac{\ell N^{2\omega}}{N},
$$

where $\boldsymbol{\eta} \setminus k_0$ is the configuration with one particle removed from $k_0$ and $a_{\boldsymbol{\eta}}$ is the combinatorial weight of the source. The constants depend on $\xi, \omega, \nu, \varepsilon$ alone.

## Depends on

- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation.md)

## Proof depends on

- [The short-range dynamics approximate the eigenvector moment flow](short-range-approximation.md)
- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation.md)
- [Isotropic local semicircle law](../../local-laws-and-rigidity/isotropic-local-semicircle-law.md)

## Expansion

The difference between the cutoff observable and the full one splits into three terms: the first, from commuting the local average with the short-range semigroup, is controlled by finite speed of propagation; the second, between the short-range and the full semigroup, by the short-range approximation, which costs $C N^{\omega} N t / \ell$; the third by the isotropic local semicircle law on the event $A_1$. A complete expansion states the flattened initial data, the local average and the weight $a_{\boldsymbol{\eta}}$ of the $n$-particle form as pages of their own.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301](https://arxiv.org/abs/1312.1301): Section 7.2, the cutoff dynamics (7.6), Lemma 7.3 with its displays (7.8) and (7.9), and the three-term decomposition of its proof.
