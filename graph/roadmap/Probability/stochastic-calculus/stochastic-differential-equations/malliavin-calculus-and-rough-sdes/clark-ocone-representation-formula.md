# Clark–Ocone martingale representation formula

Every Malliavin-differentiable functional $F \in \mathbb{D}^{1,2}$ on classical Wiener space equals $\mathbb{E}[F]$ plus the Itô integral of the conditional expectations $\mathbb{E}[D_t F \mid \mathcal{F}_t]$.

Let $(B_t)_{0 \le t \le T}$ ($T > 0$) be a one-dimensional standard Brownian motion with augmented natural filtration $(\mathcal{F}_t)_{0 \le t \le T}$, and let $H = L^2([0, T])$. For every Wiener functional $F \in \mathbb{D}^{1,2}$, the process $t \mapsto \mathbb{E}[D_t F \mid \mathcal{F}_t]$ (taken in a progressively measurable version) belongs to $L^2([0, T] \times \Omega)$ and satisfies the **Clark–Ocone formula**

$$
F = \mathbb{E}[F] + \int_0^T \mathbb{E}[D_t F \mid \mathcal{F}_t]\, dB_t \qquad \mathbb{P}\text{-almost surely}.
$$

This explicitly identifies the integrand in Itô's Brownian martingale representation theorem as the conditional expectation of the Malliavin derivative.

## Depends on

- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)
- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](malliavin-derivative-and-sobolev-spaces.md)

## Proof depends on

- [Itô integral as an element of $L^2$](../../it-integral/ito-integral-l2.md)
- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](malliavin-derivative-and-sobolev-spaces.md)
- [Skorokhod divergence operator and Malliavin integration by parts](skorokhod-divergence-and-malliavin-integration-by-parts.md)

## Sources

- D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Probability and Its Applications, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28329-3), Chapter 1, Section 1.3, Proposition 1.3.14.
- D. Ocone, *Malliavin's calculus and stochastic integral representations of functionals of diffusion processes*, Stochastics 12 (1984), 161–185, [DOI](https://doi.org/10.1080/17442508408833299).
- D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of Kansas, <http://web.archive.org/web/20250909115259/https://nualart.ku.edu/Course.pdf>, Theorem 8.1.
