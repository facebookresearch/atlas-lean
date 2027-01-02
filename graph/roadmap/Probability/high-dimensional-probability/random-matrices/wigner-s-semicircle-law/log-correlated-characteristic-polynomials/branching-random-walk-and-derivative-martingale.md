# Branching random walk and the critical derivative martingale

A one-dimensional branching random walk assigns random spatial displacements to the edges of a supercritical Galton–Watson tree, generating a tree-indexed log-correlated field whose extremal statistics are governed by the additive martingale $W_n$ and the critical derivative martingale $D_n$.

Let $\mathcal{L}$ be the law of a finite (or locally finite) point process on $\mathbb{R}$ representing the relative positions of the children of an individual. Starting from a single particle at the origin $0$ at generation $n = 0$, each particle $u$ at generation $n$ independently reproduces according to an independent copy of $\mathcal{L}$ shifted by its current position $V(u) \in \mathbb{R}$, producing the **branching random walk (BRW)** $(V(u))_{|u| = n}$ indexed by the genealogical tree $\mathcal{T}$ (where $|u|$ denotes the generation of $u$). Define the logarithmic moment generating function

$$
\psi(\theta) := \log \mathbb{E}\!\left[\sum_{|u| = 1} e^{-\theta V(u)}\right] \in (-\infty, \infty], \qquad \theta \in \mathbb{R}.
$$

Assume the **boundary case** normalization (achievable by the affine rescaling $V(u) \mapsto \theta^* V(u) + |u|\psi(\theta^*)$ whenever there exists $\theta^* > 0$ satisfying $\theta^* \psi'(\theta^*) = \psi(\theta^*)$ with finite $\psi''(\theta^*) > 0$):

$$
\psi(1) = 0, \qquad \psi'(1) = 0, \qquad \sigma^2 := \psi''(1) \in (0, \infty).
$$

With respect to the natural filtration $\mathcal{F}_n = \sigma(V(u) : |u| \le n)$, two canonical martingales govern the extremal particles:

1. **Critical additive martingale:** $W_n := \sum_{|u| = n} e^{-V(u)}$ (which converges almost surely to $0$ in the boundary case).
2. **Critical derivative martingale:**

    $$
    D_n := \sum_{|u| = n} V(u)\, e^{-V(u)},
    $$

    obtained as minus the $\theta$-derivative of $\sum_{|u| = n} e^{-\theta V(u) - n\psi(\theta)}$ at $\theta = 1$. Under the Biggins–Kyprianou $L(\log L)^2$ integrability condition, $D_n$ converges almost surely to a strictly positive finite random variable $D_\infty > 0$ on the survival event of $\mathcal{T}$.

## Depends on

- [The Kesten–Stigum theorem](../../../../branching-processes/galton-watson-process/kesten-stigum-l-log-l-criterion.md)

## Proof depends on

- [The Kesten–Stigum theorem](../../../../branching-processes/galton-watson-process/kesten-stigum-l-log-l-criterion.md)

## Sources

- E. Aïdékon, *Convergence in law of the minimum of a branching random walk*, Ann. Probab. 41 (2013), no. 3A, 1362–1426, [DOI](https://doi.org/10.1214/12-AOP750), Section 1, equations (1.1)–(1.4).
- J. D. Biggins and A. E. Kyprianou, *Measure change in multitype branching*, Adv. in Appl. Probab. 36 (2004), no. 2, 544–581, [DOI](https://doi.org/10.1239/aap/1086957585), Section 5.
- Z. Shi, *Branching Random Walks*, Lecture Notes in Mathematics 2151, Springer (2015), [Springer](https://doi.org/10.1007/978-3-319-25372-5), Chapter 1 and Chapter 5.
