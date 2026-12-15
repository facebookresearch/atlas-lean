# Smooth embeddings

Let $\mathbb{K}$ be a nontrivially normed field, let $n\in\mathbb{N}\cup\{\infty,\omega\}$, and let $E$ and $E'$ be normed $\mathbb{K}$-vector spaces carrying models with corners $I$ on $E$ (with model space $H$) and $J$ on $E'$ (with model space $G$). Let $M$ and $N$ be topological spaces with atlases of charts with values in $H$ and in $G$ respectively. A map $f:M\to N$ is a $C^n$ embedding when it is a $C^n$ immersion (locally of the form $u\mapsto L(u,0)$ in suitable charts, with one complement $F$ for all points) and a topological embedding, that is a homeomorphism onto its image with the subspace topology.

## Idea

Embeddings are the maps whose images are honest submanifolds: locally a slice of the target, and with the topology the target induces. Neither half of the definition implies the other. The figure-eight curve is an immersion but not injective; a line of irrational slope wound on a torus is an injective immersion whose image does not carry the subspace topology. Conversely, $t\mapsto(t^2,t^3)$ from $\mathbb{R}$ to $\mathbb{R}^2$ is smooth and a homeomorphism onto the cusp curve, but its derivative vanishes at $0$, so it is not an immersion.

An injective immersion from a compact manifold into a Hausdorff manifold is automatically an embedding, which is how embeddings are often produced.

## Statements

- [Smooth embeddings](smooth-embedding.md) — the definition.

## Sources

- Mathlib, [`Manifold.IsSmoothEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothEmbedding.lean#L69 "Manifold.IsSmoothEmbedding").
