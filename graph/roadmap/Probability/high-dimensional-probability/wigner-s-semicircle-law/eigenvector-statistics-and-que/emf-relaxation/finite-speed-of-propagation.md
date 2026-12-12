# Finite speed of propagation for the eigenvector moment flow

Under eigenvalue rigidity, the short-range eigenvector moment flow moves a configuration only a lattice distance of order $\ell$: the transition weight to a configuration farther than $N^{\varepsilon}\ell$ away is exponentially small.

Fix $n \ge 1$ and a cutoff $\ell \ge N t$. For configurations $\boldsymbol{\eta}, \boldsymbol{\xi} \in \Omega_n$ with particle sites $x_1 \le \dots \le x_n$ and $y_1 \le \dots \le y_n$ listed with multiplicity, let

$$
d(\boldsymbol{\eta}, \boldsymbol{\xi}) = \sum_{\alpha=1}^n |x_\alpha - y_\alpha| = \min_{\sigma} \sum_{\alpha=1}^n |x_\alpha - y_{\sigma(\alpha)}|,
$$

the minimum over permutations of $\{1, \dots, n\}$, and write $r_s(\boldsymbol{\eta}, \boldsymbol{\xi}) = (U_{\mathcal{S}}(0, s)\delta_{\boldsymbol{\eta}})(\boldsymbol{\xi})$ for the weight the short-range semigroup gives.

**Lemma.** Suppose the eigenvalue path satisfies the rigidity estimate with an exponent $\omega$ such that $N^{\omega} \ll \ell$, and let $\alpha, \varepsilon > 0$. Then for every $D > 0$ and large enough $N$:

1. uniformly in $s \ge 0$ and in configurations $\boldsymbol{\eta}$ supported in $[\![\alpha N, (1-\alpha)N]\!]$, every $\boldsymbol{\xi}$ with $d(\boldsymbol{\eta}, \boldsymbol{\xi}) > N^{\varepsilon}\ell$ satisfies

    $$
    \mathbb{P}\left( r_s(\boldsymbol{\eta}, \boldsymbol{\xi}) > e^{-N^{\varepsilon/2}} \right) = O(N^{-D});
    $$

2. uniformly in $s \ge 0$ and in configurations $\boldsymbol{\eta}$ supported in $[\![1, N]\!]$, the same bound holds for every $\boldsymbol{\xi}$ with $d(\boldsymbol{\eta}, \boldsymbol{\xi}) > N^{1/3+\varepsilon}\ell^{2/3}$.

Here $\mathbb{P}$ is the law of the Dyson Brownian motion of the eigenvalues.

## Depends on

- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)
- [The resolvent control events of the eigenvector moment flow](resolvent-control-events.md)

## Proof depends on

- [Short-range and long-range parts of the eigenvector moment flow](short-and-long-range-decomposition.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Classical eigenvalue locations of the semicircle law](../../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)

## Expansion

The proof builds weights from the classical eigenvalue locations: with $\nu = N/\ell$ and a mollifier at scale $1/\nu$, the distance $|x - \gamma_i|$ to the $i$-th classical location is cut off outside the bulk and smoothed into a function $\psi_i$ with $\|\psi_i'\|_\infty \le 1$ and $\|\psi_i''\|_\infty \le \nu$. These weights cancel the singularity of the rates, so a Gronwall estimate on an exponential moment of the lattice distance runs up to the stopping time at which rigidity fails, and that time is beyond the horizon except on an event of probability $O(N^{-D})$. A complete expansion states the construction of the weights and the Gronwall step as pages of their own.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); numbering of [arXiv:1312.1301](https://arxiv.org/abs/1312.1301): Section 6, equation (6.3) and the definition of $r_s$ before Lemma 6.2, Lemma 6.2 and its proof with the stopping time (6.5).
