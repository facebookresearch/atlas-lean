# Whitney embedding theorem for compact manifolds

Let $E$ be a finite-dimensional real normed vector space, let $I$ be a model with corners on $E$ (boundary and corners are allowed), and let $M$ be a smooth ($C^\infty$) manifold modelled on $I$ that is Hausdorff and compact. Then for some $n$ there is a $C^\infty$ map $e:M\to\mathbb{R}^n$ that is a closed embedding and whose differential is injective at every point.

## Idea

Cover the compact manifold by finitely many charts $\varphi_1,\dots,\varphi_k$ and choose smooth bump functions $\rho_i$ such that the interiors of the sets where $\rho_i=1$ already cover $M$ (every point has a neighbourhood on which some $\rho_i$ is identically $1$), each $\rho_i$ supported inside the domain of $\varphi_i$. The map $x\mapsto(\rho_1(x)\varphi_1(x),\rho_1(x),\dots,\rho_k(x)\varphi_k(x),\rho_k(x))$ is smooth, injective, and near each point one of its components is a chart, so its differential is injective. An injective continuous map from a compact space to a Hausdorff space is a closed embedding.

This is the easy form of Whitney's theorem: it gives some Euclidean space, with no control on the dimension. The sharper results embed an $m$-dimensional manifold into $\mathbb{R}^{2m+1}$ (weak form) or $\mathbb{R}^{2m}$ (strong form) and need Sard's theorem or more. Its use is conceptual: every compact abstract manifold is a submanifold of some $\mathbb{R}^n$.

## Statements

- [Compact manifolds embed in Euclidean space](compact-manifolds-embed-in-euclidean-space.md) — the main statement.

## Sources

- Mathlib, [`exists_embedding_euclidean_of_compact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/WhitneyEmbedding.lean#L132 "exists_embedding_euclidean_of_compact").
