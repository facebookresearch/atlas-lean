# Metric compatibility and zero torsion of the canonical connection

Let $M$ be a $C^2$ manifold, possibly with boundary or corners, modelled on a finite-dimensional real normed space, and give its tangent bundle a $C^1$ Riemannian metric $g$. Let $\nabla$ be the canonical covariant derivative defined from $g$ by the Koszul formula: for vector fields $X$, $Y$, $Z$ that are differentiable at a point $x$,

$$2\,g(\nabla_XY,Z)=X\,g(Y,Z)+Y\,g(Z,X)-Z\,g(X,Y)-g(Y,[X,Z])-g(Z,[Y,X])+g(X,[Z,Y])\quad\text{at }x,$$

which determines $\nabla Y$ at $x$ by duality, while $\nabla Y=0$ at a point where $Y$ is not differentiable. Then $\nabla$ is metric-compatible, $X\,g(Y,Z)=g(\nabla_XY,Z)+g(Y,\nabla_XZ)$ at every point where $X$, $Y$ and $Z$ are differentiable, and its torsion tensor vanishes: $\nabla_XY-\nabla_YX=[X,Y]$ at every point where $X$ and $Y$ are differentiable. In particular this is an assertion about that operator, not merely the existence of an operator satisfying the two laws. It requires neither completeness of the manifold nor the absence of boundary or corners.

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Proposition 15.10 (p. 433), for a smooth metric on a smooth manifold: the connection determined by the Koszul formula is the unique metric, torsion-free connection.
