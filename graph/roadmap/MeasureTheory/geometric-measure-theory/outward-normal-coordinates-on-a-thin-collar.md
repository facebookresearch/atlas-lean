# Outward normal coordinates on a thin exterior collar

Let $n\ge2$ and let $\Omega\subset\mathbb R^n$ be a bounded domain with smooth boundary $S$. Write $\nu(y)$ for the outward unit normal at $y\in S$ and $T_y S=\nu(y)^\perp$ for the tangent hyperplane translated to the origin. Put $d(x)=\inf_{z\in\Omega}|x-z|$.

There are $a>0$ and $M<\infty$ such that

$$
\Phi:S\times(0,a)\longrightarrow\{x:0<d(x)<a\},\qquad
\Phi(y,t)=y+t\nu(y)
$$

is a $C^1$ diffeomorphism with $d(\Phi(y,t))=t$. Its absolute volume Jacobian relative to Euclidean surface area times $dt$ satisfies

$$
J(y,t)=\left|\det\!\left(I+tD_S\nu(y)\right)\right|,
\qquad |J(y,t)-1|\le Mt\quad(y\in S,\ 0<t<a).
$$

Here $D_S\nu(y):T_yS\to T_yS$ differentiates the normal in tangent directions, $I$ is the identity on $T_yS$, and the absolute volume Jacobian is the absolute determinant of $D\Phi$ in orthonormal bases of $T_yS\times\mathbb R$ and $\mathbb R^n$.

## Depends on

- [Has Smooth Boundary](../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Diffeomorphism of class C^n](../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md)
- [Determinant of a linear map](../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Normalized Hausdorff measure](../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md)

## Proof depends on

- [The distance to a nonempty set vanishes exactly on its closure](../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md)
- [Inverse function theorem](../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Expansion

- Supply a uniform positive normal radius for the compact smooth boundary, with unique nearest-point projection on the exterior side. Identify the projection and the positive distance as the inverse coordinates, including on boundary components around holes.
- Give the tangential and normal columns of the differential in local charts. Bound the coefficients of the determinant polynomial uniformly over the compact boundary and choose the width so the determinant stays nonzero.

## Sources

- Graziano Crasta and Annalisa Malusa, *The Distance Function from the Boundary in a Minkowski Space*, [arXiv:math/0612226v1](https://arxiv.org/pdf/math/0612226v1), 9 December 2006, §4, pp. 12–21, in particular Lemma 4.1, Proposition 4.6, Lemma 4.10 and Theorems 4.13 and 4.16. Use the Euclidean norm and negative signed distance in their inward-normal convention.
- Daniel Cibotaru and Jorge de Lira, *A Note on the Area and Coarea Formulas*, [arXiv:1305.2968v1](https://arxiv.org/pdf/1305.2968v1), 13 May 2013, §5, proof of Theorem 5.3, p. 15, equation (5.6), and §6, Definition 6.1 and the determinant formula following it, p. 17, with the Euclidean unit ball and the outer normal.
