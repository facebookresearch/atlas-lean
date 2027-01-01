# Duality and reversibility of the eigenvector moment flow

Conditioned on the Dyson eigenvalue path, the normalized eigenvector projection moments $f_t(\boldsymbol{\eta})$ solve the parabolic equation $\partial_t f_t = \mathcal{B}(t) f_t$, and the generator $\mathcal{B}(t)$ is reversible with respect to an explicit combinatorial equilibrium measure $\pi$.

Fix $N \ge 2$, $\beta \in \{1, 2\}$, a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$, and a total particle number $n \ge 1$. Conditioned on a non-colliding eigenvalue trajectory $\boldsymbol{\lambda} = (\lambda(t))_{t \ge 0}$ of Dyson Brownian motion, let $f_t : \Omega_n \to \mathbb{R}$ be the normalized eigenvector moment observable and $\mathcal{B}(t)$ the eigenvector moment flow generator on $\Omega_n = \{\boldsymbol{\eta} \in \mathbb{Z}_{\ge 0}^N : \sum_{k=1}^N \eta_k = n\}$. Then:

1. **Moment-flow duality (forward equation):** for all $t > 0$ and every configuration $\boldsymbol{\eta} \in \Omega_n$,

    $$
    \partial_t f_t(\boldsymbol{\eta}) = (\mathcal{B}(t) f_t)(\boldsymbol{\eta}).
    $$

2. **Reversibility:** define the strictly positive weight $\pi : \Omega_n \to (0, \infty)$ by

    $$
    \pi(\boldsymbol{\eta}) := \prod_{k=1}^N \phi(\eta_k), \qquad \phi(m) := \begin{cases} \dfrac{(2m - 1)!!}{(2m)!!} & \text{if } \beta = 1, \\[6pt] 1 & \text{if } \beta = 2, \end{cases}
    $$

    with $\phi(0) := 1$. For every $t > 0$, the generator $\mathcal{B}(t)$ is self-adjoint on $\ell^2(\Omega_n, \pi)$: for all $g, h : \Omega_n \to \mathbb{R}$,

    $$
    \sum_{\boldsymbol{\eta} \in \Omega_n} \pi(\boldsymbol{\eta})\, g(\boldsymbol{\eta}) (\mathcal{B}(t) h)(\boldsymbol{\eta}) = -\frac{1}{2} \sum_{\boldsymbol{\eta} \in \Omega_n} \sum_{i \ne j} \pi(\boldsymbol{\eta})\, r_{ij}(\boldsymbol{\eta}, t)\, \bigl(g(\boldsymbol{\eta}^{ij}) - g(\boldsymbol{\eta})\bigr)\bigl(h(\boldsymbol{\eta}^{ij}) - h(\boldsymbol{\eta})\bigr),
    $$

    where $r_{ij}(\boldsymbol{\eta}, t) = c_{ij}(t) \cdot \eta_i(1 + 2\eta_j)$ for $\beta = 1$ (and $c_{ij}(t) \cdot \eta_i(1 + \eta_j)$ for $\beta = 2$), with the convention that summands with $\eta_i = 0$ vanish identically.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)

## Proof depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 3, Theorem 3.1 and Proposition 3.2; for $\beta = 1$ the rate printed in Theorem 3.1 is twice the one used here, as explained on the page of the flow.
