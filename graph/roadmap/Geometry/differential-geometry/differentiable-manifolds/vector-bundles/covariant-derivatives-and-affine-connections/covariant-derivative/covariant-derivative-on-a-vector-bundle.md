# Covariant derivative on a vector bundle

Let $k$ be a nontrivially normed field, $I$ a model with corners on a normed $k$-space $E$, $M$ a charted space with model $I$, and $F$ a normed $k$-space. Let $V\to M$ be a fibre bundle with model fibre $F$ whose fibres $V_x$ are $k$-vector spaces that are topological additive groups with continuous scalar multiplication. A covariant derivative on $V$ consists of a map $\nabla$ with the following properties. It sends every section $\sigma$ of $V$, with no regularity assumed, to a family of continuous $k$-linear maps $(\nabla\sigma)(x):T_xM\to V_x$, $x\in M$, where the tangent space $T_xM$ is a copy of $E$. At every $x\in M$ it satisfies:

- $\nabla(\sigma+\sigma')(x)=\nabla\sigma(x)+\nabla\sigma'(x)$ whenever the sections $\sigma$ and $\sigma'$ are differentiable at $x$;
- $\nabla(g\sigma)(x)(v)=g(x)\,\nabla\sigma(x)(v)+dg_x(v)\,\sigma(x)$ for all $v\in T_xM$, whenever the section $\sigma$ and the function $g:M\to k$ are differentiable at $x$.

A section $\sigma$ is differentiable at $x$ when $y\mapsto(y,\sigma(y))$ into the total space is differentiable at $x$, and $dg_x:T_xM\to k$ is the manifold derivative of $g$. In the usual notation, $\nabla_X\sigma(x)$ is $(\nabla\sigma)(x)(X(x))$.

## Sources

- Mathlib, [`CovariantDerivative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean#L366 "CovariantDerivative").
