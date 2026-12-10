# A closed interval is a manifold with boundary

Let $x < y$ be real numbers; the inequality is a standing hypothesis. Give $[x,y]$ the topology induced from $\mathbb{R}$. Its charted-space structure, modelled on the one-dimensional half-space $\mathbb{H}^1=\{t\in\mathbb{R}^1:t_0\ge0\}$, has two charts:

- the left chart, defined on $[x,y)$, sends $z$ to $z-x$;
- the right chart, defined on $(x,y]$, sends $z$ to $y-z$.

The chart at $z$ is the left chart when $z < y$ and the right chart otherwise. Then for every $n\in\mathbb{N}\cup\{\infty,\omega\}$, $[x,y]$ is a $C^n$ manifold for the half-space model with corners of dimension $1$.

## Sources

- Mathlib, [`instIsManifoldIcc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Real.lean#L554 "instIsManifoldIcc").
