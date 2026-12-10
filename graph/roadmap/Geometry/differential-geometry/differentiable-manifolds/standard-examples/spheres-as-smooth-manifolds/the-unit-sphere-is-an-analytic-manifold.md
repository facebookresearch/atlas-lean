# The unit sphere is an analytic manifold

Let $E$ be a real inner product space and $n$ a natural number such that $E$ has dimension $n+1$ over $\mathbb{R}$. Let $S=\{x\in E:\|x\|=1\}$ be the unit sphere, with the topology induced from $E$, and give it its stereographic charts: the atlas consists of the stereographic charts $S\setminus\{v\}\to\mathbb{R}^n$ for $v\in S$, and the chart at a point $p$ is the one projecting from $-p$. Here $\mathbb{R}^n$ is the Euclidean space of real $n$-tuples with the Euclidean norm.

Then $S$ is a manifold of class $C^\omega$ (analytic) for the model with corners given by the identity of $\mathbb{R}^n$: every transition map between two charts of this atlas is analytic on its domain.

## Sources

- Mathlib, [`EuclideanSpace.instIsManifoldSphere`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L386 "EuclideanSpace.instIsManifoldSphere").
