# Definition of a smooth embedding

Let $\mathbb{K}$ be a nontrivially normed field, let $n\in\mathbb{N}\cup\{\infty,\omega\}$, and let $E$ and $E'$ be normed $\mathbb{K}$-vector spaces carrying models with corners $I$ on $E$ (with model space $H$) and $J$ on $E'$ (with model space $G$). Let $M$ and $N$ be topological spaces with atlases of charts with values in $H$ and in $G$ respectively. A map $f:M\to N$ is a $C^n$ embedding when it is both

1. a $C^n$ immersion with respect to $I$ and $J$: there is one normed $\mathbb{K}$-vector space $F$ such that around every $x\in M$ and $f(x)$ there are charts of the maximal $C^n$ atlases, the first mapped by $f$ into the second, in which $f$ reads $u\mapsto L(u,0)$ for some continuous linear isomorphism $L:E\times F\to E'$; and
2. a topological embedding: $f$ is injective and the topology of $M$ is the one induced by $f$ from $N$, so that $f$ is a homeomorphism onto its image with the subspace topology.

Source: Mathlib, [`Manifold.IsSmoothEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothEmbedding.lean#L69 "Manifold.IsSmoothEmbedding").
