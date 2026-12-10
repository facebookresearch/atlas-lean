# Smooth embeddings

Let $\mathbb{K}$ be a nontrivially normed field, let $n\in\mathbb{N}\cup\{\infty,\omega\}$, and let $E$ and $E'$ be normed $\mathbb{K}$-vector spaces carrying models with corners $I$ on $E$ (with model space $H$) and $J$ on $E'$ (with model space $G$). Let $M$ and $N$ be topological spaces with atlases of charts with values in $H$ and in $G$ respectively. A map $f:M\to N$ is a $C^n$ embedding when it is a $C^n$ immersion (locally of the form $u\mapsto L(u,0)$ in suitable charts, with one complement $F$ for all points) and a topological embedding, that is a homeomorphism onto its image with the subspace topology.

## Idea

The immersion condition describes the map in a neighbourhood of each point. The embedding condition also compares the whole source with its image, using the topology inherited from the target.

## Statements

- [Definition of a smooth embedding](smooth-embedding.md) — the definition.
- [Open subsets embed by inclusion](inclusion-of-an-open-subset.md)
- [Products of smooth embeddings](product-of-embeddings.md)

## Sources

- Mathlib, [`Manifold.IsSmoothEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothEmbedding.lean#L69 "Manifold.IsSmoothEmbedding").
