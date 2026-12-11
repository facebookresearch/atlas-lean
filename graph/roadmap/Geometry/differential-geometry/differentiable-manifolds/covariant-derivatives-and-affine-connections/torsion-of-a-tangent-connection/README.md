# Torsion of a tangent connection

Let $M$ be a $C^2$ manifold with model with corners $I$ on a complete finite-dimensional normed space over a complete nontrivially normed field $k$. For a connection $\nabla$ on the tangent bundle and a point $x$, its torsion is a continuous $k$-bilinear map $T_x:T_xM\times T_xM\to T_xM$. It measures the difference between $(\nabla_XY-\nabla_YX)(x)$ and the Lie bracket $[X,Y]_x$ when $X$ and $Y$ are differentiable at $x$. No metric or smoothness assumption on the connection is needed.

## Idea

Why should an expression involving derivatives depend on just two vectors? Replace $Y$ by $fY$ for a scalar function $f$ differentiable at $x$. Both $\nabla_X(fY)$ and $[X,fY]$ acquire the term $X(f)Y$ at $x$. Subtracting the bracket cancels that term, leaving only the factor $f(x)$ multiplying the torsion. The same cancellation in the other slot lets us change either field away from $x$ without changing the answer, provided its value at $x$ stays fixed and it remains differentiable there.

Curvature compares **successive** covariant derivatives of a third field. Here each derivative is taken just once. The torsion of a space curve, which describes the turning of its osculating plane, is a different notion too.

## Statements

- [The pointwise torsion tensor](torsion-tensor.md) — the map on one tangent space.
- [Evaluating torsion on two fields](torsion-on-vector-fields.md) — how to compute that map using field values and first derivatives.
- [The bracket criterion for zero torsion](torsion-free-bracket-criterion.md) — how an identity on fields detects vanishing on every tangent space.

## Sources

- [Mathlib, `CovariantDerivative.Torsion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Torsion.lean#L109-L154), for the model, the tensor and the two identities.
- Y.-T. Siu, [*Fundamental Theorem of Riemannian Geometry*, §3](https://people.math.harvard.edu/~siu/math230a/fundamental_theorem_of_riemannian_geometry.pdf), for the coordinate-free interpretation on smooth real manifolds. For background on connections, see J. M. Lee, [*Introduction to Riemannian Manifolds*, 2nd ed.](https://doi.org/10.1007/978-3-319-91755-9).
- Tau Ceti, *Riemannian Geometry*: [the torsion correction in §1.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L1066-L1069) and [the torsion-free identity used in §1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L1377-L1378).
