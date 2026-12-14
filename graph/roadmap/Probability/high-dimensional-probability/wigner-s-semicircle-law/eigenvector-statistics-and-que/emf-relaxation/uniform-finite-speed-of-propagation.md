# Finite speed of propagation holds uniformly with overwhelming probability

The finite-speed estimate holds, with overwhelming probability, for every time of the horizon and every pair of configurations at once, which is the form the bulk relaxation argument uses.

**Lemma.** Let $n \ge 1$, let $H(0)$ be a generalized Wigner matrix and let $\boldsymbol{\lambda}$ be its eigenvalue path under the flow of the [resolvent control events](resolvent-control-events.md). Let $\alpha, \theta > 0$, let $t = t(N) > 0$ and let the cutoff satisfy $\ell = \ell(N) \ge N t$ with $N^{\omega}/\ell \to 0$ for the exponent $\omega > 0$ of the rigidity event that the [finite-speed lemma](finite-speed-of-propagation.md) uses. Then for every $D > 0$ there is $N_0$ such that for $N \ge N_0$, with probability at least $1 - N^{-D}$, the eigenvalue path satisfies

$$
r_s(\boldsymbol{\zeta}, \boldsymbol{\zeta}') < e^{-N^{\theta/2}}
\qquad \text{for all } 0 \le s \le t \text{ and all } \boldsymbol{\zeta}, \boldsymbol{\zeta}' \in \Omega_n
\text{ with } \boldsymbol{\zeta} \subset [\![\alpha N, (1-\alpha)N]\!] \text{ and } d(\boldsymbol{\zeta}, \boldsymbol{\zeta}') > N^{\theta}\ell,
$$

with $r_s$ and $d$ as on the [finite-speed page](finite-speed-of-propagation.md). Call this the **uniform finite speed estimate with parameter $\theta$ and margin $\alpha$ at the cutoff $\ell$**. This is the hypothesis the bulk relaxation theorem carries.

## Depends on

- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation.md)
- [The resolvent control events are overwhelmingly likely](resolvent-control-events-are-likely.md)

## Expansion

The single-pair estimate holds with probability $1 - O(N^{-D'})$ for every $D'$, and the configurations of $n$ particles are polynomially many, so a union bound over pairs gives the statement at a fixed time; the time direction follows either from a grid of polynomially many times with the continuity of $s \mapsto r_s$, or from the stopping time of the single-pair proof, which is one event for all $s \le t$ at once. A good expansion links a page for whichever of the two routes the source's proof gives.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 7.3, the paragraph of the proof of Theorem 7.1 that deduces equation (7.17) from Lemma 6.2 and assumes it thereafter.
