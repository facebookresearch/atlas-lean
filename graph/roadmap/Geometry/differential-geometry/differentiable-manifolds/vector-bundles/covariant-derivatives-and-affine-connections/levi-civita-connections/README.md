# Levi-Civita connections

Let $M$ be a $C^2$ manifold with a model with corners on a finite-dimensional real normed space. Suppose its tangent spaces carry inner products inducing their given topologies and forming a $C^1$ section $g$ of the bundle of continuous bilinear forms. A covariant derivative on $TM$ is a Levi-Civita connection when it preserves $g$ (its metric derivative vanishes) and its torsion tensor is zero.

## Idea

The two conditions compare different things. Metric compatibility governs differentiation of a scalar pairing; zero torsion governs what happens when two vector fields exchange roles. Together they determine the derivative of a field wherever that field is differentiable.

## Statements

- [The Levi-Civita conditions on a tangent connection](torsion-free-metric-connection.md)
- [The constructed connection satisfies both conditions](constructed-connection-is-levi-civita.md)
- [Uniqueness at a point of differentiability](pointwise-uniqueness-on-differentiable-fields.md)

## Background

- [Metric connections](../metric-connections/README.md)
- [Torsion of a tangent connection](../torsion-of-a-tangent-connection/README.md)

## In Mathlib

- [The Koszul formula at a point where the three fields are differentiable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean#L214 "CovariantDerivative.IsLeviCivitaConnection.apply_eq").
