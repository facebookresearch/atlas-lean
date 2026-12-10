# The product rule characterises metric compatibility

Let $M$ be a $C^1$ manifold with a model with corners on a real normed space. Let $V\to M$ be a $C^1$ real vector bundle with finite-dimensional normed model fibre, whose fibres have inner products inducing their norms. Suppose these inner products $g_x$ form a $C^1$ section of the bundle of continuous bilinear forms. Let $\nabla$ be a covariant derivative on $V$.

The tensor $\nabla g$ vanishes identically if and only if the following holds. For every point $x$, every tangent vector field $X$ and every two sections $s,t$ of $V$, all three differentiable at $x$, set $v=X(x)$ and $f(y)=g_y(s(y),t(y))$. Then

$$
df_x(v)=g_x(\nabla_v s,t(x))+g_x(s(x),\nabla_v t).
$$

Source: Mathlib, [`CovariantDerivative.isMetricCompatible_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Metric.lean#L170 "CovariantDerivative.isMetricCompatible_iff").
