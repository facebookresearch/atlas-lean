# A parameter test for Kozyakin's matrix pair

Let $L$ be the polynomial lift, $d=2-3\pi t^3$, $u=1-t^4$ and $v=1-t^2$. Write $G$ for the image of $L$ after forgetting $c$. For every semialgebraic set $X$ of ordered pairs of real $2\times2$ matrices, the set

$$
\{t:\exists A,B,\ (t,A,B)\in G\ \land\ (A,B)\in X\}
$$

is semialgebraic. It is the projection to $t$ of $(\mathbb R\times X)\cap G$, with $G$ itself given by the following tests without an auxiliary coordinate:

$$
v\ge0,\quad d\ne0,\quad B_{11}\ge0,\quad B_{11}^2=u^2v,\quad
B_{22}=B_{11},\quad B_{21}=ut,\quad B_{12}=-ut,
$$

$$
dA_{11}=2B_{11},\quad dA_{12}=-2ut,\quad A_{21}=A_{22}=0.
$$

## Depends on

- [Semialgebraic set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic.md)
- [A polynomial lift of Kozyakin's matrix pair](polynomial-lift-of-kozyakins-matrix-pair.md)

## Proof depends on

- [Equality of two polynomial values](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic-eval-eq.md)
- [Nonnegativity of a polynomial](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic-eval-nonneg.md)
- [Nonvanishing of a polynomial](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic-eval-ne-zero.md)
- [Intersection of semialgebraic sets](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/inter.md)
- [Cylinder over a semialgebraic set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/preimage-tail.md)
- [Has Semialgebraic Projections](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/has-semialgebraic-projections.md), over the real numbers
- [Coordinate images of semialgebraic sets](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-projection/image-comp.md)
- [Equality with a real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt-eq-iff-eq-sq.md)

## Expansion

Use $u\ge0$ on the parameter interval to recover $B_{11}=u\sqrt v$ from its sign and square. Do not divide by $u$ at the endpoints. Verify the coordinate projection over the reals.

## Sources

Derived here. For the matrix formulas see A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, arXiv:1504.03761v1, §2, proof of Theorem 3, pp. 8–9.
