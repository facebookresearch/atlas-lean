# Kozyakin's family is a semialgebraic curve of matrix pairs

Let $E = \{t \in [-1, 1] : 3\pi t^3 \ne 2\}$, and for $t \in E$ put

$$
A_1(t)=\frac{1-t^4}{1-3\pi t^3/2}
\begin{bmatrix}
\sqrt{1-t^2}&-t\\
0&0
\end{bmatrix},
\qquad
A_2(t)=(1-t^4)
\begin{bmatrix}
\sqrt{1-t^2}&-t\\
t&\sqrt{1-t^2}
\end{bmatrix}.
$$

Then the graph

$$
\{(t, A_1(t), A_2(t)) : t \in E\} \subset \mathbb R \times \mathbb R^8
$$

is a [semialgebraic set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic.md). Consequently, for every semialgebraic set $X$ of pairs of real $2 \times 2$ matrices, viewed in $\mathbb R^8$, the set $\{t \in E : (A_1(t), A_2(t)) \in X\}$ is a semialgebraic subset of $\mathbb R$.

## Depends on

- [Semialgebraic set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [A polynomial lift of Kozyakin's matrix pair](polynomial-lift-of-kozyakins-matrix-pair.md)
- [A parameter test for Kozyakin's matrix pair](parameter-test-for-kozyakins-matrix-pair.md)
- [Has Semialgebraic Projections](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/has-semialgebraic-projections.md), over the real numbers
- [Coordinate images of semialgebraic sets](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-projection/image-comp.md)

## Expansion

Project the lift along $c$ and use its unique fibre over each allowed parameter. Compare both matrix formulas with the proof of Theorem 3, in particular the factor $2$ when clearing the first denominator. Check the real projection theorem for the parameter test.

## Sources

The main result is derived here. The matrices are those of [Kozyakin's family](alternating-joint-spectral-radius-in-kozyakins-family.md), here for every $t \in E$, and the following source is credited for their formulas only.

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003). Locators refer to the [open version, arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §2, Theorem 3 and its proof, pp. 8–9 (not read; unverified).
