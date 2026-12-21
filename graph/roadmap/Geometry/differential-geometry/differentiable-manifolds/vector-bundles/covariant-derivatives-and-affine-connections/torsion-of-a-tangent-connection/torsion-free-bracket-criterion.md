# The bracket criterion for zero torsion

Let $M$ be a $C^2$ manifold with model with corners $I$ on a complete finite-dimensional normed space over a complete nontrivially normed field. For a connection $\nabla$ on $TM$, the following are equivalent:

1. At every $x\in M$, $T_x(u,v)=0$ for all $u,v\in T_xM$.
2. For every $x\in M$ and all tangent fields $X,Y$ on $M$ differentiable at $x$, one has $(\nabla_XY)(x)-(\nabla_YX)(x)=[X,Y]_x$.

For the forward implication, evaluate the zero tensor on $X(x),Y(x)$. Conversely, fix a point and any two tangent vectors there. Each vector extends to a field differentiable at that point, so the bracket identity for those two fields makes torsion vanish on the chosen vectors. This tests the whole tensor, not just a pair of fields whose bracket happens to vanish.

## Sources

- Mathlib, [`CovariantDerivative.torsion_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Torsion.lean#L141 "CovariantDerivative.torsion_eq_zero_iff").
- Tau Ceti, [*Riemannian Geometry*, §1.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L1377-L1378), where the torsion-free bracket identity enters submersion geometry.
