# Skorokhod divergence operator and Malliavin integration by parts

The Skorokhod integral (divergence operator) $\delta = D^*$ is defined as the closed $L^2$-adjoint of the Malliavin derivative $D$ via the integration-by-parts duality $\mathbb{E}[\langle DF, u \rangle_H] = \mathbb{E}[F\, \delta(u)]$.

Let $W$ be an isonormal Gaussian process over a separable real Hilbert space $H$, and let $D : \mathbb{D}^{1,2} \subset L^2(\Omega) \to L^2(\Omega; H)$ be the Malliavin derivative. Define $\operatorname{Dom}(\delta)$ as the set of $u \in L^2(\Omega; H)$ for which there exists a constant $C_u < \infty$ such that $|\mathbb{E}[\langle DF, u \rangle_H]| \le C_u \|F\|_{L^2(\Omega)}$ for every $F \in \mathbb{D}^{1,2}$. For each $u \in \operatorname{Dom}(\delta)$, there exists a unique $\delta(u) \in L^2(\Omega)$, called the **Skorokhod integral** (or **divergence**) of $u$, satisfying the **Malliavin integration-by-parts formula**

$$
\mathbb{E}\bigl[\langle DF, u \rangle_H\bigr] = \mathbb{E}\bigl[F\, \delta(u)\bigr] \qquad \text{for all } F \in \mathbb{D}^{1,2}.
$$

Moreover:

1. For $F \in \mathbb{D}^{1,2}$ and $u \in \operatorname{Dom}(\delta)$ with $F u \in L^2(\Omega; H)$ and $F\delta(u) - \langle DF, u \rangle_H \in L^2(\Omega)$, one has $Fu \in \operatorname{Dom}(\delta)$ and $\delta(Fu) = F\delta(u) - \langle DF, u \rangle_H$.

2. On classical Wiener space $H = L^2([0, T])$, every progressively measurable process $u \in L^2([0, T] \times \Omega)$ belongs to $\operatorname{Dom}(\delta)$ and $\delta(u) = \int_0^T u_t\, dB_t$ coincides with the Itô integral.

## Depends on

- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)
- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](malliavin-derivative-and-sobolev-spaces.md)

## Proof depends on

- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)
- [Isonormal Gaussian process and Wiener chaoses](isonormal-gaussian-process-and-wiener-chaos.md)
- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](malliavin-derivative-and-sobolev-spaces.md)

## Sources

- D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Probability and Its Applications, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28329-3), Chapter 1, Section 1.3, Definition 1.3.1, Proposition 1.3.3, and Proposition 1.3.11.
- D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of Kansas, <http://web.archive.org/web/20250909115259/https://nualart.ku.edu/Course.pdf>, Definition 5.4, property (30) and Theorem 5.7.
