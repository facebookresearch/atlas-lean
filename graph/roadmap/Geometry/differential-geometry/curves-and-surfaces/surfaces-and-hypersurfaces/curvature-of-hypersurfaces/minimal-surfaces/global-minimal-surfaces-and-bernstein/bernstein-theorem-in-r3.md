# Bernstein's theorem for minimal graphs in three-space

Every entire $C^2$ solution $u : \mathbb{R}^2 \to \mathbb{R}$ of the minimal surface equation on the plane is an affine linear function, so the only entire minimal graphs in $\mathbb{R}^3$ are planes.

Let $u \in C^2(\mathbb{R}^2)$ satisfy the nonparametric minimal surface equation

$$\operatorname{div}\!\left(\frac{\nabla u}{\sqrt{1 + |\nabla u|^2}}\right) = 0 \qquad \text{everywhere on } \mathbb{R}^2,$$

equivalently $(1 + u_y^2) u_{xx} - 2 u_x u_y u_{xy} + (1 + u_x^2) u_{yy} = 0$ on $\mathbb{R}^2$. Then there exist constants $a, b, c \in \mathbb{R}$ such that $u(x, y) = ax + by + c$ for all $(x, y) \in \mathbb{R}^2$.

The hypothesis that $u$ is defined on all of $\mathbb{R}^2$ is essential: Scherk's minimal surface is a non-affine minimal graph over the open square $(-\pi/2, \pi/2)^2$.

## Depends on

- [The height equation and Scherk’s graph](../height-equation.md)
- [Second fundamental form, shape operator, and curvatures of a surface](../../../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md)

## Proof depends on

- [The height equation and Scherk’s graph](../height-equation.md)
- [Weierstrass–Enneper representation of minimal surfaces](weierstrass-enneper-representation.md)
- [Second variation of area and stability of minimal surfaces](second-variation-of-area-and-stability.md)

## Sources

- S. Bernstein, *Sur un théorème de géométrie et ses applications aux équations aux dérivées partielles du type elliptique*, Comm. Soc. Math. Kharkov (2) 15 (1915–1917), 38–45.
- R. Osserman, *A Survey of Minimal Surfaces*, 2nd ed., Dover, 1986, §5, Theorem 5.4.
- T. H. Colding and W. P. Minicozzi II, [*A Course in Minimal Surfaces*](https://doi.org/10.1090/gsm/121), AMS GSM 121, 2011, Ch. 1, §5, Theorem 1.18, pp. 21–24.
