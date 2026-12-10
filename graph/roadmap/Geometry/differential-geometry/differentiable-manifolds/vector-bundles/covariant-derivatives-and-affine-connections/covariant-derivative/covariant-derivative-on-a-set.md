# Covariant derivative on a set

Let $k$ be a nontrivially normed field, $I$ a model with corners on a normed $k$-space $E$, $M$ a charted space with model $I$, and $F$ a normed $k$-space. Let $V\to M$ be a fibre bundle with model fibre $F$ whose fibres $V_x$ are $k$-vector spaces that are topological additive groups with continuous scalar multiplication. Let $s\subseteq M$ be a set, by default all of $M$. Let $\nabla$ be a map that sends each section $\sigma$ of $V$ to a family of continuous $k$-linear maps $(\nabla\sigma)(x):T_xM\to V_x$, $x\in M$. Then $\nabla$ is a covariant derivative on $s$ if, for every $x\in s$:

- $\nabla(\sigma+\sigma')(x)=\nabla\sigma(x)+\nabla\sigma'(x)$ whenever the sections $\sigma$ and $\sigma'$ are differentiable at $x$;
- $\nabla(g\sigma)(x)(v)=g(x)\,\nabla\sigma(x)(v)+dg_x(v)\,\sigma(x)$ for all $v\in T_xM$, whenever the section $\sigma$ and the function $g:M\to k$ are differentiable at $x$.

Nothing is required at points outside $s$.

## Sources

- Mathlib, [`IsCovariantDerivativeOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean#L92 "IsCovariantDerivativeOn").
