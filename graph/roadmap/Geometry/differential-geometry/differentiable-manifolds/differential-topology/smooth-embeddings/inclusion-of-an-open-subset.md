# Open subsets embed by inclusion

Let $M$ be a $C^n$ manifold with a model with corners in a normed vector space over a nontrivially normed field, for $n\in\mathbb N\cup\{\infty,\omega\}$. For every open subset $U\subseteq M$, including the empty set, give $U$ its induced charts and the same model as $M$.

The inclusion $U\to M$ is a [$C^n$ embedding](smooth-embedding.md): it is a homeomorphism onto its image with the subspace topology, and in suitable charts around each point and its image it is a coordinate inclusion $u\mapsto(u,0)$. There is one complementary normed space for the zero coordinate across all points of $U$, though the charts may vary from point to point.

Source: Mathlib, [`Manifold.IsSmoothEmbedding.of_opens`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothEmbedding.lean#L88 "Manifold.IsSmoothEmbedding.of_opens").
