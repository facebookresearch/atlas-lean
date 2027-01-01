# Algebraic symmetries of the curvature of a metric of any signature

Let $g$ be a smooth metric of any signature (nondegenerate and symmetric) on a smooth manifold, with Levi-Civita connection $\nabla$: the connection that is compatible with the metric, $X\,g(Y,Z)=g(\nabla_XY,Z)+g(Y,\nabla_XZ)$, and has zero torsion, $\nabla_XY-\nabla_YX=[X,Y]$. These two defining properties are the ones used below, for every signature; for a positive definite $g$ this is the [canonical connection](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/canonical-connection-laws.md), a special case. Let $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$. For vector fields $X,Y,Z,W$:

1. $R(X,Y)=-R(Y,X)$;
2. $g(W,R(X,Y)Z)=-g(Z,R(X,Y)W)$;
3. $R(X,Y)Z+R(Y,Z)X+R(Z,X)Y=0$ (the first Bianchi identity).

In a frame $(e_a)$ with $R_{abcd}=g(e_a,R(e_c,e_d)e_b)$ these read $R_{abcd}=-R_{abdc}$, $R_{abcd}=-R_{bacd}$ and $R_{abcd}+R_{acdb}+R_{adbc}=0$. The value of $R(X,Y)Z$ at a point depends only on the values of $X,Y,Z$ there.

## Depends on

- [Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md), the case of signature $(-,+,\ldots,+)$
- [Covariant derivative on a vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md)

## Proof depends on

- [Curvature expression of a covariant derivative on extensions](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/extend-curvature.md), for the independence of the extensions in the smooth case
- [Antisymmetry of the curvature expression](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/extend-curvature-antisymm.md), for item 1
- The Jacobi identity for the Lie bracket of vector fields, and the vanishing torsion $\nabla_XY-\nabla_YX=[X,Y]$ and the metric compatibility of the Levi-Civita connection, for items 2 and 3

## Expansion

Compare the three items with the treatment of the Riemann tensor in the lecture notes cited below.

## Sources

- Sean M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019v1, §3, pp. 78–79, (3.76)–(3.79) (not read; unverified): background, for the symmetries of the Riemann tensor.
- The statement for any signature and its proof are derived here.
