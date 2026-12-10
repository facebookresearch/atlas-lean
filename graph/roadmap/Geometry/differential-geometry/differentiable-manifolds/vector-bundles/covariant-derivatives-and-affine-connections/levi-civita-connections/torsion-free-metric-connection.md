# The Levi-Civita conditions on a tangent connection

Let $M$ be a $C^2$ manifold with a model with corners on a finite-dimensional real normed space. Suppose its tangent spaces carry inner products inducing their given topologies and forming a $C^1$ section $g$ of the bundle of continuous bilinear forms. A covariant derivative $\nabla$ on $TM$ is a Levi-Civita connection if it satisfies both of the following conditions:

- It is metric compatible: $\nabla g=0$.
- Its torsion tensor is zero.

For tests of these two conditions on fields, see the [product-rule criterion for metric compatibility](../metric-connections/product-rule-for-a-metric-connection.md) and the [bracket criterion for zero torsion](../torsion-of-a-tangent-connection/torsion-free-bracket-criterion.md).

Source: Mathlib, [`CovariantDerivative.IsLeviCivitaConnection`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean#L201 "CovariantDerivative.IsLeviCivitaConnection").
