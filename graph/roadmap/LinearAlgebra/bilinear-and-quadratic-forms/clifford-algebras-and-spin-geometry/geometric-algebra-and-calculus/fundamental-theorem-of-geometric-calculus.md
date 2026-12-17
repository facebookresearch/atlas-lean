# Fundamental Theorem of Geometric Calculus

On a compact oriented $m$-dimensional vector manifold with boundary, the directed volume integral of the tangential vector derivative acting on a pair of multivector fields equals the directed boundary integral of their product.

Let $M \subset \mathbb{R}^{p, q}$ be a compact oriented $m$-dimensional $C^1$ embedded manifold with smooth (or piecewise-$C^1$) boundary $\partial M$ ($m \ge 1$) such that the induced metrics on $M$ and $\partial M$ are nondegenerate everywhere. Equip $\partial M$ with the **outward-first induced boundary orientation**, so that at each $x \in \partial M$ with outward unit normal $\hat{n}(x) \in T_x M$ ($\hat{n}(x) \perp T_x \partial M$, $\hat{n}(x)^2 = \varepsilon_n \in \{\pm 1\}$), the directed boundary volume element satisfies $I_m(x) = \hat{n}(x)\, I_{m-1}(x)$, i.e. $d^{m-1} x = \hat{n}(x)^{-1} I_m(x)\, |d^{m-1} x|$.

**Theorem (Fundamental Theorem of Geometric Calculus; Hestenes–Sobczyk).** Let $F, G : M \to C\ell(p, q)$ be $C^1$ multivector fields on a neighborhood of $M$ in $\mathbb{R}^{p, q}$ (or intrinsic $C^1$ fields on $M$), and let $\partial = P_{TM}(\nabla)$ be the tangential vector derivative on $M$. Then

$$
\int_M \bigl(\dot{F}\, \dot{\partial}\, d^m x\, G + F\, \dot{\partial}\, d^m x\, \dot{G}\bigr) = \oint_{\partial M} F\, d^{m-1} x\, G,
$$

where overdots mark the factor differentiated by $\partial$ while preserving algebraic multiplication order (explicitly, $\dot{F}\,\dot{\partial}\, d^m x\, G = \sum_{j=1}^m (\partial_j F)\, e^j\, d^m x\, G$ and $F\,\dot{\partial}\, d^m x\,\dot{G} = \sum_{j=1}^m F\, e^j\, d^m x\, (\partial_j G)$). In particular, setting $F \equiv 1$ gives the one-sided boundary theorem

$$
\int_M \dot{\partial}\, d^m x\, \dot{G} = \oint_{\partial M} d^{m-1} x\, G.
$$

(When $m = 1$, $M$ is an oriented curve from $a$ to $b$, $d^1 x = dx$, the outward-first $0$-blade is $I_0(b) = +1$ at $b$ and $I_0(a) = -1$ at $a$, and the theorem reduces to $\int_a^b (dx \cdot \nabla) G = G(b) - G(a)$.)

## Depends on

- [Directed multivector integration on vector manifolds](directed-integration-on-vector-manifolds.md)

## Proof depends on

- [Directed multivector integration on vector manifolds](directed-integration-on-vector-manifolds.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- D. Hestenes and G. Sobczyk, [*Clifford Algebra to Geometric Calculus*](https://doi.org/10.1007/978-94-009-6292-7), D. Reidel / Springer, 1984, Ch. 7.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 6, §6.4 (p. 183).
