# Second fundamental form, shape operator, and curvatures of a surface

On an oriented smooth embedded surface $S \subset \mathbb{R}^3$ with unit normal $N$, the second fundamental form $\mathrm{II}_p(u, v) = \langle -dN_p(u), v \rangle$ is the symmetric bilinear form of the shape operator, whose determinant and half-trace give Gaussian curvature $K$ and mean curvature $H$.

Let $S \subset \mathbb{R}^3$ be an oriented smooth embedded surface with smooth unit normal (Gauss map) $N : S \to S^2$. At each $p \in S$, the **shape operator** (Weingarten map) is the self-adjoint linear endomorphism $S_p = -dN_p : T_p S \to T_p S$, and the **second fundamental form** is the symmetric bilinear form

$$\mathrm{II}_p(w_1, w_2) = \langle S_p(w_1), w_2 \rangle = -\langle dN_p(w_1), w_2 \rangle \qquad (w_1, w_2 \in T_p S).$$

In a smooth regular patch $X : U \to S$ compatible with $N$, the coefficients are $e = \langle X_{uu}, N \rangle$, $f = \langle X_{uv}, N \rangle$, and $g = \langle X_{vv}, N \rangle$. The eigenvalues $\kappa_1, \kappa_2 \in \mathbb{R}$ of $S_p$ are the **principal curvatures**, and the **Gaussian curvature** $K$ and **mean curvature** $H$ are

$$K = \det(S_p) = \kappa_1 \kappa_2 = \frac{eg - f^2}{EG - F^2}, \qquad H = \frac{1}{2}\operatorname{tr}(S_p) = \frac{\kappa_1 + \kappa_2}{2} = \frac{eG - 2fF + gE}{2(EG - F^2)}.$$

Since $EG - F^2 > 0$ on $U$, both quotients are smooth; reversing $N \mapsto -N$ negates $S_p$, $\mathrm{II}_p$, and $H$, while leaving $K$ unchanged.

## Depends on

- [First fundamental form of an embedded surface](first-fundamental-form-of-a-surface.md)
- [Orienting a smooth surface in three-space](../../orientation-of-an-embedded-surface.md)
- [How a changing tangent space determines the shape operator](../../curvature-of-hypersurfaces/normal-derivative.md)
- [Reading principal curvatures from second-order contact](../../curvature-of-hypersurfaces/quadratic-contact.md)

## Proof depends on

- [First fundamental form of an embedded surface](first-fundamental-form-of-a-surface.md)
- [How a changing tangent space determines the shape operator](../../curvature-of-hypersurfaces/normal-derivative.md)

## Sources

- M. P. do Carmo, [*Differential Geometry of Curves and Surfaces*](https://store.doverpublications.com/products/9780486806990), Prentice-Hall, 1976 (rev. 2nd ed., Dover, 2016), §§3-2–3-3, pp. 136–157.
- B. O'Neill, [*Elementary Differential Geometry*](https://doi.org/10.1016/C2009-0-05241-6), rev. 2nd ed., Academic Press, 2006, Ch. 5, §§5.1–5.3.
