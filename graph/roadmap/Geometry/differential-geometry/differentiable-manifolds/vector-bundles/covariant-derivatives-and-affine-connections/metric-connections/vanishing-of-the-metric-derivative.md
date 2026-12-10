# Metric compatibility as vanishing of a tensor

Let $M$ be a charted space with a model with corners on a real normed space. Let $V\to M$ be a $C^1$ real vector bundle with finite-dimensional normed model fibre, whose fibres have inner products inducing their norms. Suppose these inner products $g_x$ form a $C^1$ section of the bundle of continuous bilinear forms. Let $\nabla$ be a covariant derivative on $V$.

The connection is metric compatible when the tensor $\nabla g$ is zero: at every $x\in M$ it vanishes on every pair in $V_x$ and every direction $v\in T_xM$. Here $\nabla g$ measures the difference between the derivative of a pairing and the two terms obtained by differentiating its entries. On sections $s,t$ differentiable at $x$ its value is

$$
(\nabla g)_x(s(x),t(x))(v)
 = d(g(s,t))_x(v)-g_x(\nabla_v s,t(x))-g_x(s(x),\nabla_v t),
$$

where $g(s,t)(y)=g_y(s(y),t(y))$.

Source: Mathlib, [`CovariantDerivative.IsMetricCompatible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Metric.lean#L155 "CovariantDerivative.IsMetricCompatible").
