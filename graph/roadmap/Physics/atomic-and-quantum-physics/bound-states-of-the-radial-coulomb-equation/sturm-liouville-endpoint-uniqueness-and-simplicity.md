# Endpoint uniqueness and simplicity of Sturm–Liouville eigenvalues

Let $\tau u = \frac{1}{r}\bigl(-(pu')' + qu\bigr)$ be a regular-interior Sturm–Liouville differential expression on an open interval $(a, b)$ with real coefficients, and let $A$ be a self-adjoint realization of $\tau$ in $L^2((a, b), r\,dx)$ defined by separated boundary conditions at any limit-circle endpoints (and no boundary condition at any limit-point endpoint). For every $\lambda \in \mathbb{R}$:

1. If $\tau$ is in the *limit-point* case at an endpoint $c \in \{a, b\}$ (not every solution of $(\tau - z)u = 0$ lies in $L^2$ near $c$), then up to scalar multiples there is at most one solution of $(\tau - \lambda)u = 0$ that is square integrable near $c$.
2. If $\tau$ is in the *limit-circle* case at $c$ (every solution of $(\tau - z)u = 0$ lies in $L^2$ near $c$), then any two solutions of $(\tau - \lambda)u = 0$ satisfying the same separated boundary condition at $c$ have vanishing Wronskian and are therefore linearly dependent.

Consequently, every eigenvalue of $A$ is simple, meaning each [eigenspace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md) of $A$ has dimension at most one.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Eigenspace of an endomorphism](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)

## Proof depends on

None.

## Expansion

- Prove that if $(\tau - \lambda)u = 0$ has two linearly independent solutions square integrable near $c$, then every solution of $(\tau - z)u = 0$ for every $z \in \mathbb{C}$ is square integrable near $c$ (Teschl, 2014, Section 9.2, pp. 227–228, Theorem 9.9).
- Prove that in the limit-circle case at $c$, any two solutions of $(\tau - \lambda)u = 0$ obeying the same separated boundary condition $W_c(v, u) = 0$ have vanishing Wronskian $W(u_1, u_2) = 0$ (Teschl, 2014, Section 9.2, p. 228, remark following Theorem 9.10).
- Prove that two solutions of $(\tau - \lambda)u = 0$ with vanishing Wronskian are linearly dependent (used without proof in Teschl, 2014, Section 9.2, p. 228, remark following Theorem 9.10).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=240), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.2, pp. 227–228, Theorem 9.9 and the simplicity remark after Theorem 9.10.
