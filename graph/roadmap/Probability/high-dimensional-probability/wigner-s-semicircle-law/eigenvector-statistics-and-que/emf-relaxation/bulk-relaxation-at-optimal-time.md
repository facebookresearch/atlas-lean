# Bulk relaxation of the eigenvector moment flow at the optimal time

In the bulk the eigenvector moment flow relaxes to $1$ already at time $t = N^{-1+\varepsilon}$: localizing the maximum principle with finite speed of propagation gives the bound $C N^{-c}$.

**Theorem.** Let $n \ge 1$ and let $\alpha, \varepsilon > 0$ be arbitrarily small, set $t = N^{-1+\varepsilon}$ and let the short-range cutoff be $\ell = N^{\delta} N t$ for a small $\delta > 0$. There is $\omega_0 > 0$ such that the following holds. Assume that for some $0 < \xi < \omega < \omega_0$ the matrix path $(H(s))_{0 \le s \le 1}$ lies in the event $A_1(\mathbf{q}, \omega, \xi, N)$ of the [resolvent control events](resolvent-control-events.md), and that the finite speed of propagation estimate holds along the path, in the form: for every small $c > 0$, uniformly in configurations $\boldsymbol{\eta}$ supported in $[\![\alpha N, (1-\alpha)N]\!]$ and in $\boldsymbol{\xi}$ with $d(\boldsymbol{\eta}, \boldsymbol{\xi}) > N^{c}\ell$, one has $r_s(\boldsymbol{\eta}, \boldsymbol{\xi}) < e^{-N^{c/2}}$ for $0 \le s \le t$ and large enough $N$. Let $f$ solve the eigenvector moment flow with that matrix and that path. Then there is $c > 0$ such that for all large enough $N$,

$$
\sup_{\boldsymbol{\eta} \in \Omega_n,\ \boldsymbol{\eta} \subset [\![\alpha N, (1-\alpha)N]\!]} \bigl| f_t(\boldsymbol{\eta}) - 1 \bigr| \le C N^{-c}.
$$

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](../dyson-eigenvector-flow-and-moment-flow.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)
- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation.md)

## Proof depends on

- [The short-range dynamics approximate the eigenvector moment flow](short-range-approximation.md)
- [Finite speed of propagation for the eigenvector moment flow](finite-speed-of-propagation.md)
- [The isotropic law for the cutoff eigenvector moment flow](cutoff-dynamics-isotropic-law.md)
- [Global relaxation of the eigenvector moment flow by the maximum principle](global-relaxation-maximum-principle.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)

## Proof outline

The flow $f_t$ is first replaced by the solution $g_t$ of the cutoff dynamics: the short-range approximation bounds the part of their difference coming from the long-range jumps by $N^{1+\omega}t/\ell$, and finite speed of propagation makes the part coming from the flattened initial data exponentially small. The maximum of $g_s$ is then attained in the bulk, again by finite speed of propagation, since near the edge $g_s - 1$ is exponentially small, and the isotropic law for the cutoff dynamics turns the maximum principle of the global estimate into a contraction inequality at the bulk scale, which integrates to $N^{-c}$ at $t = N^{-1+\varepsilon}$. The case of $n$ particles follows by induction on the number of particles.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301v6): Section 7.3, Theorem 7.4 with its display (7.16) and its proof, and equation (7.17) for the finite speed of propagation assumption.
