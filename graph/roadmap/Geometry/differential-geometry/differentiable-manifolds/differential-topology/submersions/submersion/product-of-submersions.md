# Products of submersions

Let $K$ be a nontrivially normed field and $n\in\mathbb N\cup\{\infty,\omega\}$. Let $M_1,M_2,N_1,N_2$ be $C^n$ manifolds with models with corners in normed $K$-vector spaces. If $f_i:M_i\to N_i$ is a $C^n$ submersion for each $i=1,2$, then

$$
M_1\times M_2\longrightarrow N_1\times N_2,\qquad (x_1,x_2)\longmapsto (f_1(x_1),f_2(x_2))
$$

is a $C^n$ submersion for the product models. Here a submersion has a projection as its local form: on extended charts of the maximal $C^n$ atlases around each point and its image, it projects onto the first factor after a continuous linear isomorphism of the source model. The second factor is a single normed space for the whole map, and the source chart domain maps into the target chart domain.

Source: Mathlib, [`Manifold.IsSubmersion.prodMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Submersion.lean#L643 "Manifold.IsSubmersion.prodMap").
