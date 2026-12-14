# Bulk relaxation of the eigenvector moment flow at the optimal time

In the bulk the eigenvector moment flow relaxes to $1$ already at time $t = N^{-1+\varepsilon}$: localizing the maximum principle with finite speed of propagation gives the bound $C N^{-c}$.

**Theorem.** Let $N \ge 2$, $\beta \in \{1, 2\}$, $n \ge 1$ and a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$ be given, let $\alpha, \varepsilon > 0$ be arbitrarily small, set $t = N^{-1+\varepsilon}$ and let the short-range cutoff be $\ell = N^{\delta} N t$ for a small $\delta > 0$. There are $\omega_0 > 0$ and, for all $0 < \xi < \omega < \omega_0$, constants $c, C > 0$ and a threshold $N_0$, all depending on $\alpha, \varepsilon, \delta, \omega, \xi, n$ alone, such that the following holds for every $N \ge N_0$. Assume that the pair $(H(0), \boldsymbol{\lambda})$ of initial matrix and eigenvalue path lies in the event $A(\mathbf{q}, \omega, \xi, \nu, N)$ of the [resolvent control events](resolvent-control-events.md) for some $\nu > 2$, and that the path satisfies the [uniform finite speed of propagation](uniform-finite-speed-of-propagation.md) estimate at the cutoff $\ell$. Let $f$ solve the eigenvector moment flow with that matrix and that path. Then

$$
\sup_{\boldsymbol{\zeta} \in \Omega_n,\ \boldsymbol{\zeta} \subset [\![\alpha N, (1-\alpha)N]\!]} \bigl| f_t(\boldsymbol{\zeta}) - 1 \bigr| \le C N^{-c}.
$$

The source states the hypothesis as the matrix path lying in $A_1(\mathbf{q}, \omega, \xi, N)$ together with its equation (7.17); since $f_t$ is a conditional expectation given $(H(0), \boldsymbol{\lambda})$, this page conditions on that pair, as the global relaxation theorem does.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Finite speed of propagation holds uniformly with overwhelming probability](uniform-finite-speed-of-propagation.md)

## Proof depends on

- [The short-range dynamics approximate the eigenvector moment flow](short-range-approximation.md)
- [Finite speed of propagation holds uniformly with overwhelming probability](uniform-finite-speed-of-propagation.md)
- [The isotropic law for the cutoff eigenvector moment flow](cutoff-dynamics-isotropic-law.md)
- [Global relaxation of the eigenvector moment flow by the maximum principle](global-relaxation-maximum-principle.md)
- [The resolvent control event contains rigidity and delocalization](resolvent-control-events-contain-rigidity.md)

## Proof outline

The flow $f_t$ is first replaced by the solution $g_t$ of the cutoff dynamics: the short-range approximation bounds the part of their difference coming from the long-range jumps by $N^{1+\omega}t/\ell$, and finite speed of propagation makes the part coming from the flattened initial data exponentially small. The maximum of $g_s$ is then attained in the bulk, again by finite speed of propagation, since near the edge $g_s - 1$ is exponentially small, and the isotropic law for the cutoff dynamics turns the maximum principle of the global estimate into a contraction inequality at the bulk scale, which integrates to $N^{-c}$ at $t = N^{-1+\varepsilon}$. The case of $n$ particles follows by induction on the number of particles.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 7.3, Theorem 7.4 with its display (7.16) and its proof, and equation (7.17) for the finite speed of propagation assumption.
