# A polynomial lift of Kozyakin's matrix pair

For $t\in\mathbb R$ put $d=2-3\pi t^3$ and $u=1-t^4$. In coordinates $(t,c,A,B)$, with $c$ real and $A,B$ real $2\times2$ matrices, let $L$ be given by

$$
1-t^2\ge0,\qquad d\ne0,\qquad c\ge0,\qquad c^2=1-t^2,
$$

$$
dA=2u\begin{bmatrix}c&-t\\0&0\end{bmatrix},\qquad
B=u\begin{bmatrix}c&-t\\t&c\end{bmatrix}.
$$

Then $L$ is semialgebraic in ten real coordinates. Over each $t\in[-1,1]$ with $d\ne0$ it has exactly one point, obtained by setting $c=\sqrt{1-t^2}$ and dividing the first matrix equation by $d$. All other fibres are empty.

## Depends on

- [Semialgebraic set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Equality of two polynomial values](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic-eval-eq.md)
- [Nonvanishing of a polynomial](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic-eval-ne-zero.md)
- [Nonnegativity of a polynomial](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic-eval-nonneg.md)
- [Intersection of semialgebraic sets](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/inter.md)
- [Equality with a real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt-eq-iff-eq-sq.md)

## Expansion

Read both matrix equalities entry by entry. At $t=\pm1$ both matrices vanish, but $c$ is still uniquely determined. Keep the test $d\ne0$ separate from the equations.

## Sources

Derived here. For the matrix formulas see A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, arXiv:1504.03761v1, §2, proof of Theorem 3, pp. 8–9.
