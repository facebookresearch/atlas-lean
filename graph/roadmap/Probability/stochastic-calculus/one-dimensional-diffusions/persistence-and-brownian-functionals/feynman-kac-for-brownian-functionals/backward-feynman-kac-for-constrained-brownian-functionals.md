# Backward Feynman–Kac formalism for constrained Brownian functionals

Conditioning Brownian motion to remain positive or return to the origin expresses the Laplace transforms of additive functionals of Brownian bridges, excursions, and meanders through Dirichlet resolvent Green functions of the Schrödinger operator $-\frac{1}{2}\partial_x^2 + V(x)$.

Let $V : [0, \infty) \to [0, \infty)$ be a continuous potential with $V(x) \to \infty$ as $x \to \infty$, so that the Dirichlet Schrödinger operator $H_V = -\frac{1}{2}\frac{d^2}{dx^2} + V(x)$ on $L^2((0, \infty))$ has purely discrete spectrum $0 < E_1 < E_2 < \dots$ with orthonormal eigenfunctions $(\psi_k)_{k \ge 1}$ vanishing at $0$.

**Dirichlet propagator for positive bridges.** For $x, y > 0$ and $t > 0$, the killed Feynman–Kac kernel

$$
G_V^+(x, y; t)\,dy = \mathbb{E}_x\!\left[e^{-\int_0^t V(B_s)\,ds}\,\mathbf{1}_{\{T_0 > t,\ B_t \in dy\}}\right]
$$

admits the spectral expansion $G_V^+(x, y; t) = \sum_{k=1}^{\infty} e^{-E_k t} \psi_k(x) \psi_k(y)$.

**Excursion and meander functionals.** Passing to the limit $x, y \downarrow 0$ via $x^{-1} y^{-1} G_V^+(x, y; 1)$ divided by the free excursion normalization $\lim_{x, y \downarrow 0} x^{-1} y^{-1} p_1^+(x, y) = \sqrt{2 / \pi}$ yields the exact spectral representation

$$
\mathbb{E}\!\left[\exp\!\left(-\int_0^1 V(e(t))\,dt\right)\right] = \sqrt{\frac{\pi}{2}} \sum_{k=1}^{\infty} \bigl(\psi_k'(0)\bigr)^2 e^{-E_k},
$$

and integrating $x^{-1} G_V^+(x, y; 1)$ over $y \in (0, \infty)$ yields the analogous spectral formula for the Brownian meander functional $\int_0^1 V(m(t))\,dt$. Specializing to $V(x) = s x$ recovers the Louchard–Takács formula for the Airy distribution.

## Depends on


- [Kac's resolvent Feynman–Kac formula for Brownian functionals](feynman-kac-for-brownian-additive-functionals.md)
- [Standard normalized Brownian excursion](../brownian-excursion-meander-and-airy-area/normalized-brownian-excursion.md)
- [Brownian meander and Imhof's absolute-continuity relation](../brownian-excursion-meander-and-airy-area/brownian-meander-and-imhof-relation.md)
- [Transition density of Brownian motion killed at zero](free-killed-brownian-kernel.md)

## Proof depends on


- [Kac's resolvent Feynman–Kac formula for Brownian functionals](feynman-kac-for-brownian-additive-functionals.md)
- [Standard normalized Brownian excursion](../brownian-excursion-meander-and-airy-area/normalized-brownian-excursion.md)
- [Brownian meander and Imhof's absolute-continuity relation](../brownian-excursion-meander-and-airy-area/brownian-meander-and-imhof-relation.md)
- [Louchard–Takács Laplace transform of the Airy distribution](../brownian-excursion-meander-and-airy-area/louchard-takacs-laplace-transform-of-airy-distribution.md)
- [Survival probability of Brownian motion killed at zero](free-killed-brownian-survival.md)
- [Dirichlet Airy eigenpairs for a linear potential](linear-potential-dirichlet-eigenpairs.md)
- [Squared boundary slope of a Dirichlet Airy eigenfunction](airy-dirichlet-boundary-slope.md)

## Expansion

1. Establish self-adjointness and purely discrete spectrum of the half-line Dirichlet Schrödinger operator for continuous nonnegative potentials tending to infinity. The explicit linear eigenpairs do not give this general result.
2. Identify the killed, exponentially weighted Brownian semigroup with $e^{-tH_V}$ and justify pointwise convergence of its spectral kernel series for $x,y,t>0$.
3. Derive the free boundary normalizations from the explicit killed kernel and survival probability. Establish the joint $x,y\downarrow0$ limit of $(xy)^{-1}G_V^+(x,y;1)$ and its identification, after free normalization, with the excursion Laplace transform. Establish the corresponding $x\downarrow0$ limit after integration in the terminal coordinate for the meander. Justify passing the boundary limits through the spectral sums and interchanging the terminal integral with the sum where needed.
4. Carry out the specialization to $V(x)=s x^\alpha$ for $s>0$ and $\alpha>0$ beyond the explicit linear spectral data. For $\alpha=2$, compute the squared boundary slopes of the normalized Dirichlet oscillator eigenfunctions and relate the resulting transform to the Cameron–Martin quadratic functional. For $\alpha=1$, the Airy eigenpairs and squared slopes are explicit, and the Louchard–Takács transform has its own page; deriving it from the general boundary formula still uses steps 2–3.

## Sources

- S. N. Majumdar and A. Comtet, *Airy distribution function: from the area under a Brownian excursion to the maximal height of fluctuating interfaces*, J. Stat. Phys. 119 (2005), 777–826, Section 3, [Springer](https://doi.org/10.1007/s10955-005-3022-4).
- S. N. Majumdar, *Brownian functionals in physics and computer science*, Curr. Sci. 89(12) (2005), 2076–2092, Section 4, [JSTOR](https://www.jstor.org/stable/24111270).
- P. Fitzsimmons, J. Pitman, and M. Yor, *Markovian bridges: construction, Palm interpretation, and splicing*, in *Seminar on Stochastic Processes, 1992*, Birkhäuser (1993), 101–134, [Springer](https://doi.org/10.1007/978-1-4612-0339-1_5).
