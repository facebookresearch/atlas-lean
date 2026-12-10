# Metric compatibility as vanishing of a tensor

Let $M$ be a charted space with a model with corners on a real normed space. Let $V\to M$ be a $C^1$ real vector bundle with finite-dimensional normed model fibre, whose fibres have inner products inducing their norms. Suppose these inner products $g_x$ form a $C^1$ section of the bundle of continuous bilinear forms. Let $\nabla$ be a covariant derivative on $V$.

The $C^1$ bundle condition tests the operator-valued changes of trivialization on atlas overlaps. For the metric section, the target chart uses the preferred trivialization of the bilinear-form bundle and the preferred base chart. In both cases $C^1$ means continuity and $C^1$ regularity in the preferred extended charts at a point and its image, within the range of the source model.

The connection is metric compatible when the tensor $\nabla g$ is zero: at every $x\in M$ it vanishes on every pair in $V_x$ and every direction $v\in T_xM$. For a test using sections on a $C^1$ base, see [the product-rule criterion](product-rule-for-a-metric-connection.md).

Source: Mathlib, [`CovariantDerivative.IsMetricCompatible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Metric.lean#L155 "CovariantDerivative.IsMetricCompatible").
