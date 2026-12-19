# The smooth structure sheaf and its local stalks

Let $k$ be a nontrivially normed field, and $M$ a charted topological space in the same universe as $k$. Fix a model with corners for its charts in a normed $k$-space. The associated locally ringed space has underlying space $M$ and structure sheaf $\mathcal O_M$. For each open $U\subseteq M$, the ring $\mathcal O_M(U)$ consists of smooth ($C^\infty$) functions $U\to k$, with pointwise addition, negation and multiplication, constant zero and one, and restriction of functions on passing to smaller opens. At every $x\in M$ its ring of germs $\mathcal O_{M,x}$ is local, that is, it has a unique maximal ideal. The construction itself only uses the given charted structure and model.

Source: Mathlib, [`ChartedSpace.locallyRingedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean#L132 "ChartedSpace.locallyRingedSpace").
