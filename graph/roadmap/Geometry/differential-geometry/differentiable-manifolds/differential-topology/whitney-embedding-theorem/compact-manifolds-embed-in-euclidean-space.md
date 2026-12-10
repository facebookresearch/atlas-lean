# Compact manifolds embed in Euclidean space

Let $E$ be a finite-dimensional real normed vector space, let $I$ be a model with corners on $E$ (boundary and corners are allowed), and let $M$ be a smooth ($C^\infty$) manifold modelled on $I$ that is Hausdorff and compact. Then there exist a natural number $n$ and a map $e:M\to\mathbb{R}^n$, where $\mathbb{R}^n$ is the Euclidean space with its standard model, such that

1. $e$ is $C^\infty$ with respect to $I$ and the standard model on $\mathbb{R}^n$;
2. $e$ is a closed embedding: a homeomorphism onto its image, which is closed in $\mathbb{R}^n$;
3. for every $x\in M$ the differential $de_x:T_xM\to\mathbb{R}^n$ is injective.

The statement gives no bound on $n$.

## Sources

- Mathlib, [`exists_embedding_euclidean_of_compact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/WhitneyEmbedding.lean#L132 "exists_embedding_euclidean_of_compact").
