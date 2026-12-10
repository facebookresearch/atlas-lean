# Difference of two covariant derivatives

Let $k$ be a complete nontrivially normed field, $I$ a model with corners on a normed $k$-space $E$, and $M$ a $C^1$ manifold with model $I$. Let $V\to M$ be a topological vector bundle whose model fibre $F$ is a finite-dimensional normed $k$-space, and suppose $V$ is a $C^1$ vector bundle with respect to $I$. Its fibres are topological additive groups with continuous scalar multiplication.

For two covariant derivatives $\nabla$ and $\nabla'$ on $V$, their difference assigns to each $x\in M$ a continuous linear map $D_x$ from $V_x$ to the space of continuous linear maps $T_xM\to V_x$, defined as follows. For $v\in V_x$, let $\sigma_v$ be the section of $V$ that, at each point $y$ of the base set of the chosen trivialization at $x$, is the vector of $V_y$ with the same coordinates as $v$ in that trivialization, and that is $0$ outside this base set. Then $D_x(v)=\nabla\sigma_v(x)-\nabla'\sigma_v(x)$.

## Sources

- Mathlib, [`CovariantDerivative.difference`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean#L504 "CovariantDerivative.difference").
