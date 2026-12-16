# Directed multivector integration on vector manifolds

On an oriented $m$-dimensional submanifold of $\mathbb{R}^{p,q}$ with nondegenerate induced metric, weighting the Riemannian volume measure by the unit tangent $m$-blade defines the directed volume element $d^m x$ and two-sided multivector integrals.

Let $M \subset \mathbb{R}^{p, q}$ be an oriented $C^1$ embedded $m$-dimensional submanifold ($1 \le m \le p + q$) whose induced metric on every tangent space $T_x M \subset \mathbb{R}^{p, q}$ is nondegenerate (for example, any submanifold of Euclidean space $\mathbb{R}^{n, 0}$).

1. **Unit tangent pseudoscalar and directed measure:** At each $x \in M$, let $I_m(x) \in C\ell^{(m)}(p, q)$ be the positively oriented unit $m$-blade spanning $T_x M$ (normalized so $|I_m(x)^2| = 1$, uniquely determined by the orientation of $M$). In a positively oriented local chart $x = x(u^1, \dots, u^m)$ with tangent vectors $e_j = \partial x / \partial u^j$, the **directed $m$-dimensional volume element** is

$$
d^m x = (e_1 \wedge e_2 \wedge \cdots \wedge e_m)\, du^1 \cdots du^m = I_m(x)\, |d^m x|,
$$

where $|d^m x| = |e_1 \wedge \cdots \wedge e_m|\, du^1 \cdots du^m$ is the induced unsigned volume measure.

2. **Tangential vector derivative:** Let $P_x(v) = (v \lrcorner I_m(x)) I_m(x)^{-1}$ be the orthogonal projection onto $T_x M$. The **tangential (intrinsic) vector derivative** on $M$ is $\partial = P_x(\nabla) = \sum_{j=1}^m e^j \frac{\partial}{\partial u^j}$, where $\{e^1, \dots, e^m\} \subset T_x M$ is the reciprocal tangent frame ($e^i \cdot e_j = \delta^i_j$).
3. **Directed integral:** For continuous (or integrable) multivector fields $F, G : M \to C\ell(p, q)$, the **two-sided directed integral** is defined componentwise in $C\ell(p, q)$ by

$$
\int_M F(x)\, d^m x\, G(x) = \int_M F(x)\, I_m(x)\, G(x)\, |d^m x| \in C\ell(p, q).
$$

## Depends on

- [Invertible blades, orthogonal projection, and outermorphisms](blades-projectors-and-outermorphisms.md)
- [Vector derivative and multivector differential identities](vector-derivative-and-multivector-differential-identities.md)

## Proof depends on

- [Invertible blades, orthogonal projection, and outermorphisms](blades-projectors-and-outermorphisms.md)
- [Vector derivative and multivector differential identities](vector-derivative-and-multivector-differential-identities.md)

## Sources

- D. Hestenes and G. Sobczyk, [*Clifford Algebra to Geometric Calculus*](https://doi.org/10.1007/978-94-009-6292-7), D. Reidel / Springer, 1984, Ch. 7.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 6, §§6.4–6.5 (pp. 183–219).
