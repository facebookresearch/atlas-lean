# The Levi-Civita conditions on a tangent connection

Let $M$ be a $C^2$ manifold with a model with corners on a finite-dimensional real normed space. Suppose its tangent spaces carry inner products inducing their given topologies and forming a $C^1$ section $g$ of the bundle of continuous bilinear forms. A covariant derivative $\nabla$ on $TM$ is a Levi-Civita connection if it satisfies both of the following conditions:

- It preserves the metric: the tensor $\nabla g$ is zero, so differentiating a pairing obeys the product rule.
- Its torsion tensor is zero: for vector fields $X,Y$ differentiable at a point $x$, $(\nabla_X Y-\nabla_Y X)(x)=[X,Y](x)$, where $[X,Y]$ denotes their Lie bracket.

Source: Mathlib, [`CovariantDerivative.IsLeviCivitaConnection`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean#L201 "CovariantDerivative.IsLeviCivitaConnection").
