# A nonzero Jacobian on the complementary-coordinate slice

Let $u,v,w,z$ be independent complex coordinates and put

$$
\begin{aligned}
h&=u^2+v^2+w^2+z^2,\\
\ell&=(u^2-v^2)(w^2-z^2),\\
m&=(u^2-w^2)(z^2-v^2),\\
d&=(u^2z^2-v^2w^2)(u^2+z^2-v^2-w^2).
\end{aligned}
$$

These four polynomials are algebraically independent over $\mathbb C$. With components in the displayed order and variables in the order $u,v,w,z$, their Jacobian at $(1,1,2,3)$ is

$$
\begin{pmatrix}
2&2&4&6\\
-10&10&0&0\\
16&6&-32&-18\\
100&-50&-40&60
\end{pmatrix}
$$

and has determinant $-151200$.

## Depends on

- [Jacobian matrix of a regular function](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/jacobian.md), with one row per component.
- [Algebraically independent family](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/algebraically-independent-family.md) over the complex numbers.

## Proof depends on

- The product rule for formal partial derivatives and cofactor expansion of a determinant.
- In characteristic zero a square polynomial map with nonvanishing Jacobian determinant at a point has algebraically independent components (`AlgebraicIndependent.of_eval_jacobian_det_ne_zero`).

## Expansion

Check the flattening orders against the source when applying the calculation. Differentiate before setting $u=v=1$; the second component vanishes there but its differential does not.

## Sources

- Jean-Gabriel Luque and Jean-Yves Thibon, *The polynomial invariants of four qubits*, DOI 10.1103/PhysRevA.67.042303, for the invariant problem. The computation is derived here.
