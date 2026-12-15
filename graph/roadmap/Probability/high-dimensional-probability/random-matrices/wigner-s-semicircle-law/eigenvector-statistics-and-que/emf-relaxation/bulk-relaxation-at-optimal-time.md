# Bulk relaxation of the eigenvector moment flow at the optimal time

In the bulk the eigenvector moment flow relaxes to $1$ already at time $t = N^{-1+\varepsilon}$: localizing the maximum principle with finite speed of propagation gives the bound $C N^{-c}$.

**Theorem.** Let $\beta \in \{1, 2\}$ and $n \ge 1$, and let $\alpha, \varepsilon > 0$ be arbitrarily small, with $\varepsilon < 1$. There are $\delta > 0$ with $\varepsilon + \delta < 1$, a finite-speed parameter $\theta > 0$, a margin $\alpha' > 0$ and $\omega_0 > 0$, depending on $\alpha, \varepsilon, n$ alone, and for all $\xi, \omega$ with $0 < \xi < \omega < \omega_0$ constants $c, C > 0$ and a threshold $N_0$, depending on $\alpha, \varepsilon, \omega, \xi, n$ alone, such that the following holds for every $N \ge N_0$ and every deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$. Set $t = N^{-1+\varepsilon}$ and let the short-range cutoff be $\ell = N^{\delta} N t$. Assume that the pair $(H(0), \boldsymbol{\lambda})$ of a generalized Wigner initial matrix and its eigenvalue path lies in the event $A(\mathbf{q}, \omega, \xi, \nu, N)$ of the [resolvent control events](resolvent-control-events.md) for some $\nu > 2$, and that the path satisfies the [uniform finite speed estimate](uniform-finite-speed-of-propagation.md) with parameter $\theta$ and margin $\alpha'$ at the cutoff $\ell$. Let $f$ solve the eigenvector moment flow with that matrix and that path. Then

$$
\sup_{\boldsymbol{\zeta} \in \Omega_n,\ \boldsymbol{\zeta} \subset [\![\alpha N, (1-\alpha)N]\!]} \bigl| f_t(\boldsymbol{\zeta}) - 1 \bigr| \le C N^{-c}.
$$

The source states the hypothesis as the matrix path lying in $A_1(\mathbf{q}, \omega, \xi, N)$, for $0 < \xi < \omega < \omega_0$, together with its equation (7.17), which it assumes for every small parameter and margin; since $f_t$ is a conditional expectation given $(H(0), \boldsymbol{\lambda})$, this page conditions on that pair, as the global relaxation theorem does, and fixes the one parameter and margin and the one cutoff exponent $\delta$ its proof uses; its event $A$ includes the rigidity and delocalization that the source's proof obtains from $A_1$.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Generalized Wigner matrices and stochastic domination](../../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Finite speed of propagation holds uniformly with overwhelming probability](uniform-finite-speed-of-propagation.md)

## Proof depends on

- [The short-range dynamics approximate the eigenvector moment flow](short-range-approximation.md)
- [Finite speed of propagation holds uniformly with overwhelming probability](uniform-finite-speed-of-propagation.md)
- [The isotropic law for the cutoff eigenvector moment flow](cutoff-dynamics-isotropic-law.md)
- [Global relaxation of the eigenvector moment flow by the maximum principle](global-relaxation-maximum-principle.md)

## Proof outline

The flow $f_t$ is first replaced by the solution $g_t$ of the cutoff dynamics: the short-range approximation bounds the part of their difference coming from the long-range jumps, for $n$ particles, by $N^{1+n\omega}t/\ell$, and finite speed of propagation makes the part coming from the flattened initial data exponentially small. Near the edge $g_s - 1$ is exponentially small, again by finite speed of propagation. So either the maximum of $g_s$ is already at most $1$ plus this edge error, or it is attained in the bulk; the minimum is treated in the same way. In the second case the isotropic law for the cutoff dynamics turns the maximum principle of the global estimate into a contraction inequality at the bulk scale, which integrates to $N^{-c}$ at $t = N^{-1+\varepsilon}$. The case of $n$ particles follows by induction on the number of particles.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 7.3, Theorem 7.4 with its display (7.16) and its proof, and equation (7.17) for the finite speed of propagation assumption.
