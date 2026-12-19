# Néron differential and real period of an elliptic curve over Q

For an elliptic curve $E/\mathbb{Q}$ with global minimal Weierstrass equation, the Néron differential $\omega_E = dx/(2y + a_1 x + a_3)$ is unique up to sign, and the real period $\Omega_E = \int_{E(\mathbb{R})} |\omega_E|$ integrates it over all real points of $E$.

Let $E$ be an elliptic curve over $\mathbb{Q}$ given by a global minimal Weierstrass equation $y^2 + a_1 xy + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$ with minimal discriminant $\Delta_{\min}(E) \ne 0$. The **Néron differential** of $E$ is the invariant holomorphic $1$-form

$$
\omega_E = \frac{dx}{2y + a_1 x + a_3},
$$

which is regular and everywhere nonvanishing on $E$. Because any two global minimal equations over $\mathbb{Q}$ differ by a coordinate change with $u = \pm 1$, the differential $\omega_E$ is uniquely determined up to sign $\pm 1$, so the real density $|\omega_E|$ on $E(\mathbb{R})$ is canonical.

The **real period** of $E$ is the strictly positive real integral over the real Lie group $E(\mathbb{R})$:

$$
\Omega_E = \int_{E(\mathbb{R})} |\omega_E| = c_\infty \int_{E(\mathbb{R})^0} |\omega_E|,
$$

where $E(\mathbb{R})^0$ is the connected component of the identity and $c_\infty = [E(\mathbb{R}) : E(\mathbb{R})^0] \in \{1, 2\}$ is the number of connected components of $E(\mathbb{R})$: $c_\infty = 2$ when $\Delta_{\min}(E) > 0$ and $c_\infty = 1$ when $\Delta_{\min}(E) < 0$.

## Depends on

- [Global minimal Weierstrass model over Q](global-minimal-weierstrass-model-over-q.md), for the global minimal Weierstrass equation over $\mathbb{Q}$
- [The invariant differential and an equation attaining the minimal discriminant order](../../../../AlgebraicGeometry/elliptic-curves/minimal-weierstrass-equations/invariant-differential-variable-change-o.md), for the transformation $\omega_W \mapsto u^{-1}\omega_{C \cdot W}$ of the invariant differential
- [The invariant differential of a Weierstrass equation](../../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/invariant-differential-of-a-weierstrass-equation.md), for the regular, nowhere vanishing form
- [Uniformization of a complex elliptic curve by a normalized period lattice](../../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/complex-period-uniformization/uniformization-by-a-normalized-period-lattice.md), for the complex Lie group $E(\mathbb C)$, of which $E(\mathbb R)$ is a closed subgroup

## Proof depends on

- [Global minimal Weierstrass model over Q](global-minimal-weierstrass-model-over-q.md), ensuring $u = \pm 1$ between any two global minimal models so $|\omega_E|$ is canonical
- [The invariant differential and an equation attaining the minimal discriminant order](../../../../AlgebraicGeometry/elliptic-curves/minimal-weierstrass-equations/invariant-differential-variable-change-o.md), giving $\omega_E$ up to sign
- [Real components and the sign of the minimal discriminant](real-components-and-the-discriminant-sign.md), for $c_\infty$
- [Translation invariance of the real Weierstrass differential](translation-invariance-of-the-real-weierstrass-differential.md), for $t_P^*|\omega_E|=|\omega_E|$ when translating the identity component to the component of $P$

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter III, §1, Chapter VIII, §8, and Appendix C, the notation preceding Conjecture C.16.5, pp. 42–48, 244–246, 451.
- J. E. Cremona, [*Algorithms for Modular Elliptic Curves*](https://johncremona.github.io/book/fulltext/chapter3.pdf#page=32), 2nd ed., Cambridge University Press, 1997, §3.6, p. 93 ($E(\mathbb{R})$ has two components when $\Delta > 0$ and one when $\Delta < 0$).
