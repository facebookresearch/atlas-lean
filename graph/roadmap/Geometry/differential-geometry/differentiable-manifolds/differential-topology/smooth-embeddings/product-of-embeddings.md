# Products of smooth embeddings

Let $K$ be a nontrivially normed field and $n\in\mathbb N\cup\{\infty,\omega\}$. Suppose $M_1,M_2,N_1,N_2$ are $C^n$ manifolds with models with corners in normed $K$-vector spaces. Let $f_1:M_1\to N_1$ and $f_2:M_2\to N_2$ be [$C^n$ embeddings](smooth-embedding.md). Each is a homeomorphism onto its image with the subspace topology. For each $f_i$ there is one complementary normed space $F_i$ such that, in suitable charts around each point and its image, $f_i$ is the coordinate inclusion $u\mapsto(u,0)$ with $0\in F_i$. The charts may vary with the point; $F_i$ may depend on the map but not on the point.

Then $(x_1,x_2)\mapsto(f_1(x_1),f_2(x_2))$ from $M_1\times M_2$ to $N_1\times N_2$ is a $C^n$ embedding for the product models.

Source: Mathlib, [`Manifold.IsSmoothEmbedding.prodMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothEmbedding.lean#L81 "Manifold.IsSmoothEmbedding.prodMap").
