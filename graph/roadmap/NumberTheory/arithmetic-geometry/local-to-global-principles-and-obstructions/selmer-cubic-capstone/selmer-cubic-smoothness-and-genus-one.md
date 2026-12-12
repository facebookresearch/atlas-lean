# Smoothness and Jacobian of Selmer's cubic

Selmer's plane cubic $C \colon 3x^3 + 4y^3 + 5z^3 = 0$ in $\mathbb{P}^2_{\mathbb{Q}}$ is a smooth projective curve of genus $1$ with good reduction at every prime $p \ge 7$, and its Jacobian is the elliptic curve $E \colon X^3 + Y^3 + 60 Z^3 = 0$ (Weierstrass form $v^2 = u^3 - 1555200$, minimal model $y^2 = x^3 - 24300$).

**Theorem (Geometry and Jacobian of Selmer's cubic).** Consider the projective plane curve $C \subset \mathbb{P}^2_{\mathbb{Q}}$ defined by

$$
F(x, y, z) = 3x^3 + 4y^3 + 5z^3 = 0.
$$

Then:

1. (**Smoothness and good reduction**) The partial derivatives $\partial_x F = 9x^2$, $\partial_y F = 12y^2$, $\partial_z F = 15z^2$ have no common nontrivial zero in $\overline{\mathbb{Q}}^3$ (nor in $\overline{\mathbb{F}}_p^3$ for any prime $p \notin \{2, 3, 5\}$). Thus $C$ is a smooth projective plane curve of degree $3$, hence of genus $g = \frac{(3-1)(3-2)}{2} = 1$, with smooth reduction $C_{\mathbb{F}_p}$ for all primes $p \ge 7$.
2. (**Jacobian and Weierstrass model**) The Jacobian $\operatorname{Jac}(C)$ is the elliptic curve $E \subset \mathbb{P}^2_{\mathbb{Q}}$ defined by $X^3 + Y^3 + 60 Z^3 = 0$ with identity $O = (1 : -1 : 0)$, isomorphic over $\mathbb{Q}$ to the short Weierstrass curve

$$
v^2 = u^3 - 432 \cdot 60^2 = u^3 - 1555200
$$

via $u = -720 Z / (X + Y)$ and $v = 2160 (X - Y) / (X + Y)$ for $X + Y \ne 0$ (with global minimal Weierstrass model $y^2 = x^3 - 24300$ obtained by scaling $u = 4x$, $v = 8y$, and complex multiplication by $\mathbb{Z}[\omega]$). Moreover, $C$ is a principal homogeneous space (torsor) of period dividing $3$ under $E$, with the degree-$9$ morphism $C \to E$ given on $xyz \ne 0$ by setting $A = 3x^3$, $B = 4y^3$, $C' = 5z^3$, $p = AB + BC' + C'A$, and $t - s = -(A - B)(B - C')(C' - A)$:

$$
u = -\frac{4p}{(xyz)^2}, \qquad v = \frac{4(t - s)}{(xyz)^3},
$$

which satisfies $v^2 = u^3 - 1555200$ identically on $C$.

## Expansion

Statement prerequisites:

- [Singular points of Weierstrass cubics](../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/singular-points-of-weierstrass-cubic.md)

Proof prerequisites:

- [Singular points of Weierstrass cubics](../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/singular-points-of-weierstrass-cubic.md)

## Sources

- Ernst S. Selmer, *The Diophantine equation $ax^3 + by^3 + cz^3 = 0$*, Acta Mathematica 85 (1951), 203–362, §1 and §9, <https://doi.org/10.1007/BF02395746>.
- J. W. S. Cassels, *Lectures on Elliptic Curves*, London Mathematical Society Student Texts 24, Cambridge University Press, 1991, Chapter 18, <https://doi.org/10.1017/CBO9781139172530>.
- Barry Mazur, *On the passage from local to global in number theory*, Bulletin of the American Mathematical Society 29 (1993), no. 1, 14–50, Theorem 1 with its Commentary, and §9, <https://doi.org/10.1090/S0273-0979-1993-00414-2>.
