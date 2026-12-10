# Stereographic chart with values in Euclidean space

Let $E$ be a real inner product space of dimension $n+1$ over $\mathbb{R}$, let $S$ be its unit sphere, and let $v\in S$. The stereographic chart at $v$ is the open partial homeomorphism from $S$ to the Euclidean space $\mathbb{R}^n$ obtained by composing two maps.

1. The stereographic projection from $v$. It is defined on $S\setminus\{v\}$, takes values in the hyperplane $v^\perp$, and sends $x$ to $\frac{2}{1-\langle v,x\rangle}\,\pi(x)$, where $\pi$ is the orthogonal projection of $E$ onto $v^\perp$. Its inverse sends $w\in v^\perp$ to $\frac{4w+(\|w\|^2-4)v}{\|w\|^2+4}$.
2. The linear isometric equivalence $v^\perp\to\mathbb{R}^n$ that takes coordinates in a fixed, chosen orthonormal basis of $v^\perp$ indexed by $0,\dots,n-1$.

The chart is defined on $S\setminus\{v\}$, and its target is all of $\mathbb{R}^n$.

## Sources

- Mathlib, [`stereographic'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L336 "stereographic'").
