# Finite speed of propagation holds uniformly with overwhelming probability

The finite-speed estimate holds, with overwhelming probability, for every time of the horizon and every pair of configurations at once, in both its bulk and its global form, which is how the bulk relaxation argument uses it.

**Lemma.** Let $n \ge 1$, let $H(0)$ be a generalized Wigner matrix and let $\boldsymbol{\lambda}$ be its eigenvalue path under the flow of the [resolvent control events](resolvent-control-events.md). Let $\alpha, \theta > 0$, let $t = t(N) > 0$ and let the cutoff satisfy $\ell = \ell(N) \ge N t$ with $N^{\omega}/\ell \to 0$ for some $\omega > 0$, as the [finite-speed lemma](finite-speed-of-propagation.md) requires. Then for every $D > 0$ there is $N_0$ such that for $N \ge N_0$, with probability at least $1 - N^{-D}$, the eigenvalue path satisfies $r_s(\boldsymbol{\zeta}, \boldsymbol{\zeta}') < e^{-N^{\theta/2}}$ for all $0 \le s \le t$ and all $\boldsymbol{\zeta}, \boldsymbol{\zeta}' \in \Omega_n$ with

1. $\boldsymbol{\zeta} \subset [\![\alpha N, (1-\alpha)N]\!]$ and $d(\boldsymbol{\zeta}, \boldsymbol{\zeta}') > N^{\theta}\ell$, or
2. $d(\boldsymbol{\zeta}, \boldsymbol{\zeta}') > N^{1/3+\theta}\ell^{2/3}$,

with $r_s$ and $d$ as on the [finite-speed page](finite-speed-of-propagation.md), whose two items these are, made uniform. Call this the **uniform finite speed estimate with parameter $\theta$ and margin $\alpha$ at the cutoff $\ell$**. Its first form is the source's (7.17), the hypothesis of the bulk relaxation theorem; the source's proof of the isotropic law for the cutoff dynamics also uses the second form, through Lemma 6.2(ii).

## Depends on

- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation.md)
- [The resolvent control events are overwhelmingly likely](resolvent-control-events-are-likely.md)

## Expansion

The single-pair estimate holds with probability $1 - O(N^{-D'})$ for every $D'$, and the configurations of $n$ particles are polynomially many, so a union bound over pairs gives the statement at a fixed time; the time direction needs a uniform maximal estimate, a bound on $\sup_{s \le t} r_s$. Continuity of $s \mapsto r_s$ between the points of a time grid is not enough, because the short-range rates have no uniform bound. The stopping time of the single-pair proof is one event for all $s \le t$ at once, and the maximal estimate would follow from its exponential moment bound with the supremum over $s$ up to that time inside the expectation. A good expansion links a page for this maximal estimate.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 7.3, the paragraph of the proof of Theorem 7.1 that deduces equation (7.17) from Lemma 6.2 and assumes it thereafter; and the proof of Lemma 7.3, which applies Lemma 6.2 (i) and (ii) directly.
