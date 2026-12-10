# Whitney embedding theorem

Let $E$ be a finite-dimensional real normed vector space, let $I$ be a model with corners on $E$ (boundary and corners are allowed), and let $M$ be a smooth ($C^\infty$) manifold modelled on $I$ that is Hausdorff and compact. Then for some $n$ there is a $C^\infty$ map $e:M\to\mathbb{R}^n$ that is a closed embedding and whose differential is injective at every point.

## Idea

The dimension of the Euclidean target is not prescribed. The finite bump covering gives a map that separates both points and tangent directions; in the compact case the image also carries the original topology and is closed.

## Statements

- [Compact manifolds embed in Euclidean space](compact-manifolds-embed-in-euclidean-space.md) — the main statement.
- [A finite bump covering gives an injective map into Euclidean space](finite-bump-cover.md) — the step that supplies the map with injective differential, before compactness is used to prove it is a closed embedding.

## Sources

- Mathlib, [`exists_embedding_euclidean_of_compact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/WhitneyEmbedding.lean#L132 "exists_embedding_euclidean_of_compact").
