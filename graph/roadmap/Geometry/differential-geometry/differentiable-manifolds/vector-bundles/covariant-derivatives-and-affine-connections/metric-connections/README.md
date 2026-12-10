# Metric connections

Let $M$ be a charted space with a model with corners on a real normed space. Let $V\to M$ be a $C^1$ real vector bundle with finite-dimensional normed model fibre, whose fibres have inner products inducing their norms. Suppose these inner products $g_x$ form a $C^1$ section of the bundle of continuous bilinear forms. Let $\nabla$ be a covariant derivative on $V$. It is compatible with the metric when the covariant derivative of $g$ vanishes: $(\nabla g)_x(u,w)(v)=0$ for every $x$, $u,w\in V_x$ and $v\in T_xM$.

The $C^1$ bundle condition tests the operator-valued changes of trivialization on atlas overlaps. For the metric section, the target chart uses the preferred trivialization of the bilinear-form bundle and the preferred base chart. In both cases $C^1$ means continuity and $C^1$ regularity in the preferred extended charts at a point and its image, within the range of the source model.

## Idea

For two sections differentiable at the point in question, compare the derivative of their scalar pairing with the two terms obtained by differentiating each entry in turn. The metric derivative records precisely the discrepancy.

## Statements

- [Metric compatibility as vanishing of a tensor](vanishing-of-the-metric-derivative.md)
- [The product rule characterises metric compatibility](product-rule-for-a-metric-connection.md)

## Background

- [Covariant derivative](../covariant-derivative/README.md)
- [Riemannian vector bundles](../../metrics-on-smooth-vector-bundles/riemannian-vector-bundles/README.md)

## In Mathlib

- [Evaluating the metric derivative on two sections differentiable at a point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Metric.lean#L135 "CovariantDerivative.derivMetricTensor_apply").
